import { beforeEach, describe, expect, it } from 'vitest';
import { useCustomProblemStore } from './customProblemStore';
import type { Problem } from '@/lib/problems/types';

function resetStore() {
  localStorage.clear();
  useCustomProblemStore.setState({ problems: {} });
}

function makeProblem(overrides: Partial<Omit<Problem, 'id' | 'slug'>> = {}): Omit<Problem, 'id' | 'slug'> {
  return {
    title: 'Custom Logic Warmup',
    difficulty: 'easy',
    category: 'logic',
    tags: ['custom'],
    description: 'A small custom proof problem.',
    hints: ['Try intros.'],
    prelude: '',
    template: 'Theorem demo : True.\nProof.\n  Admitted.',
    solution: 'Theorem demo : True.\nProof.\n  exact I.\nQed.',
    forbiddenTactics: ['admit', 'Admitted'],
    ...overrides,
  };
}

describe('customProblemStore', () => {
  beforeEach(() => {
    resetStore();
  });

  it('adds a custom problem with a generated id and unique slug', () => {
    const slug = useCustomProblemStore.getState().addProblem(
      makeProblem({ title: 'Modus Ponens' }),
      ['modus-ponens']
    );

    const stored = useCustomProblemStore.getState().getProblem(slug);
    expect(slug).toBe('custom-modus-ponens');
    expect(stored).not.toBeNull();
    expect(stored?.id).toMatch(/^custom-\d+$/);
    expect(stored?.title).toBe('Modus Ponens');
  });

  it('updates and deletes custom problems', () => {
    const slug = useCustomProblemStore.getState().addProblem(makeProblem(), []);

    useCustomProblemStore.getState().updateProblem(slug, {
      title: 'Updated Title',
      hints: ['Hint A', 'Hint B'],
    });

    expect(useCustomProblemStore.getState().getProblem(slug)?.title).toBe('Updated Title');
    expect(useCustomProblemStore.getState().getProblem(slug)?.hints).toEqual(['Hint A', 'Hint B']);

    useCustomProblemStore.getState().deleteProblem(slug);
    expect(useCustomProblemStore.getState().getProblem(slug)).toBeNull();
    expect(useCustomProblemStore.getState().getAllCustomProblems()).toEqual([]);
  });

  it('returns summaries marked as custom', () => {
    const slug = useCustomProblemStore.getState().addProblem(makeProblem(), []);

    const summaries = useCustomProblemStore.getState().getCustomSummaries();
    expect(summaries).toHaveLength(1);
    expect(summaries[0]).toMatchObject({
      slug,
      title: 'Custom Logic Warmup',
      isCustom: true,
    });
  });

  it('exports stored problems as formatted json', () => {
    useCustomProblemStore.getState().addProblem(makeProblem(), []);
    const exported = useCustomProblemStore.getState().exportProblems();
    const parsed = JSON.parse(exported);

    expect(parsed).toHaveLength(1);
    expect(parsed[0].title).toBe('Custom Logic Warmup');
  });

  it('imports valid problems, applies defaults, and reports skipped entries', () => {
    const payload = JSON.stringify([
      {
        title: 'Imported One',
        template: 'Theorem imported_one : True.\nProof.\n  Admitted.',
        solution: 'Theorem imported_one : True.\nProof.\n  exact I.\nQed.',
        difficulty: 'hard',
        category: 'logic',
        tags: ['imported'],
      },
      {
        title: 'Imported Two',
        template: 'Theorem imported_two : True.\nProof.\n  Admitted.',
        solution: 'Theorem imported_two : True.\nProof.\n  exact I.\nQed.',
        difficulty: 'not-valid',
        category: 'not-valid',
      },
      {
        title: 'Broken',
        template: 'Theorem broken : True.\nProof.\n  Admitted.',
      },
    ]);

    const result = useCustomProblemStore.getState().importProblems(payload);
    const problems = useCustomProblemStore.getState().getAllCustomProblems();

    expect(result).toEqual({
      imported: 2,
      errors: ['Skipped problem "Broken": missing required fields'],
    });
    expect(problems).toHaveLength(2);
    expect(problems.map((problem) => problem.title)).toEqual(['Imported One', 'Imported Two']);
    expect(problems[0]).toMatchObject({
      difficulty: 'hard',
      category: 'logic',
      tags: ['imported'],
    });
    expect(problems[1]).toMatchObject({
      difficulty: 'medium',
      category: 'logic',
      tags: [],
      forbiddenTactics: ['admit', 'Admitted'],
    });
  });

  it('rejects invalid import payloads', () => {
    expect(useCustomProblemStore.getState().importProblems('{"bad":true}')).toEqual({
      imported: 0,
      errors: ['Invalid format: expected an array'],
    });

    expect(useCustomProblemStore.getState().importProblems('not json')).toEqual({
      imported: 0,
      errors: ['Failed to parse JSON'],
    });
  });
});
