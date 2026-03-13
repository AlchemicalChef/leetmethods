import type { Problem } from '@/lib/problems/types';

import triageTransitivity from './triage-transitivity.json';
import dosageAdditivity from './dosage-additivity.json';
import diagnosisElimination from './diagnosis-elimination.json';

export const medicineProblems: Problem[] = [
  triageTransitivity as Problem,
  dosageAdditivity as Problem,
  diagnosisElimination as Problem,
];
