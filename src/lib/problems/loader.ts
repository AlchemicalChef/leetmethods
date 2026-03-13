/**
 * Problem loader and registry for LeetMethods.
 *
 * This module is the single source of truth for all built-in Coq problems.
 * Each category has a barrel file (`index.ts`) that exports its problems,
 * keeping the central loader clean and organized.
 *
 * To add a new problem: add the JSON file and register it in the
 * corresponding category's `src/content/problems/{category}/index.ts`.
 *
 * @module problems/loader
 */

import type { Problem, ProblemSummary } from './types';

import { logicProblems } from '@/content/problems/logic';
import { inductionProblems } from '@/content/problems/induction';
import { listsProblems } from '@/content/problems/lists';
import { arithmeticProblems } from '@/content/problems/arithmetic';
import { dataStructuresProblems } from '@/content/problems/data-structures';
import { relationsProblems } from '@/content/problems/relations';
import { booleansProblems } from '@/content/problems/booleans';
import { biologyProblems } from '@/content/problems/biology';
import { aviationProblems } from '@/content/problems/aviation';
import { transportationProblems } from '@/content/problems/transportation';
import { medicineProblems } from '@/content/problems/medicine';
import { engineeringProblems } from '@/content/problems/engineering';
import { logisticsProblems } from '@/content/problems/logistics';

/** The complete, ordered list of all built-in problems. */
const problems: Problem[] = [
  ...logicProblems,
  ...inductionProblems,
  ...listsProblems,
  ...arithmeticProblems,
  ...dataStructuresProblems,
  ...relationsProblems,
  ...booleansProblems,
  ...biologyProblems,
  ...aviationProblems,
  ...transportationProblems,
  ...medicineProblems,
  ...engineeringProblems,
  ...logisticsProblems,
];

/** Returns the full list of all built-in problems with complete data. */
export function getAllProblems(): Problem[] {
  return problems;
}

/** Returns lightweight summaries of all built-in problems. */
export function getProblemSummaries(): ProblemSummary[] {
  return problems.map(({ id, slug, title, difficulty, category, tags }) => ({
    id,
    slug,
    title,
    difficulty,
    category,
    tags,
  }));
}
