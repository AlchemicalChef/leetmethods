import type { Problem } from '@/lib/problems/types';

import inventoryBalance from './inventory-balance.json';
import shipmentManifest from './shipment-manifest.json';
import deliveryChain from './delivery-chain.json';

export const logisticsProblems: Problem[] = [
  inventoryBalance as Problem,
  shipmentManifest as Problem,
  deliveryChain as Problem,
];
