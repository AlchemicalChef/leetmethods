import type { Problem } from '@/lib/problems/types';

import dnaComplement from './dna-complement.json';
import strandComplement from './strand-complement.json';
import cellDivision from './cell-division-stages.json';

export const biologyProblems: Problem[] = [
  dnaComplement as Problem,
  strandComplement as Problem,
  cellDivision as Problem,
];
