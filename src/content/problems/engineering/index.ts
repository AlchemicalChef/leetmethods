import type { Problem } from '@/lib/problems/types';

import resistanceComm from './resistance-commutativity.json';
import loadDistribution from './load-distribution.json';
import materialPhase from './material-phase-cycle.json';

export const engineeringProblems: Problem[] = [
  resistanceComm as Problem,
  loadDistribution as Problem,
  materialPhase as Problem,
];
