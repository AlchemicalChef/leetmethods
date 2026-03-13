import type { Problem } from '@/lib/problems/types';

import trafficLightCycle from './traffic-light-cycle.json';
import routeDistance from './route-distance-symmetry.json';
import vehicleCapacity from './vehicle-capacity.json';

export const transportationProblems: Problem[] = [
  trafficLightCycle as Problem,
  routeDistance as Problem,
  vehicleCapacity as Problem,
];
