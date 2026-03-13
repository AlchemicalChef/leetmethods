import type { Problem } from '@/lib/problems/types';

import flightClearance from './flight-clearance.json';
import altitudeTransitivity from './altitude-transitivity.json';
import preflightChecklist from './preflight-checklist.json';

export const aviationProblems: Problem[] = [
  flightClearance as Problem,
  altitudeTransitivity as Problem,
  preflightChecklist as Problem,
];
