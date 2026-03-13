import type { Problem } from '@/lib/problems/types';

import negbInvolutive from './negb-involutive.json';
import andbComm from './andb-comm.json';
import andbTrueIff from './andb-true-iff.json';
import orbTrueIff from './orb-true-iff.json';

export const booleansProblems: Problem[] = [
  negbInvolutive as Problem,
  andbComm as Problem,
  andbTrueIff as Problem,
  orbTrueIff as Problem,
];
