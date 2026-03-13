/**
 * Single source of truth for all problem categories in LeetMethods.
 *
 * Every category is defined once here. The `Category` type, display labels,
 * colors, descriptions, ordering, and mastery achievement metadata are all
 * derived from the `CATEGORIES` array. Adding a new category requires only
 * adding an entry to this array — all downstream consumers update automatically.
 *
 * @module problems/category-registry
 */

/* ============================================================================
 * Category Definition
 * ========================================================================= */

export interface CategoryDefinition {
  /** URL-safe identifier used as the discriminant (e.g. 'data-structures') */
  id: string;
  /** Human-readable display name (e.g. 'Data Structures') */
  label: string;
  /** Tailwind background color class for category indicators */
  color: string;
  /** One-line description shown on the home page */
  description: string;
  /** Emoji icon for mastery achievement */
  icon: string;
  /** Title for the mastery achievement */
  masteryTitle: string;
  /** Override for the mastery achievement ID (defaults to `${id}-master`) */
  masteryId?: string;
}

/* ============================================================================
 * Category Registry
 *
 * Canonical display order — foundational topics first, domain applications last.
 * ========================================================================= */

export const CATEGORIES: readonly CategoryDefinition[] = [
  // Core Coq topics
  { id: 'logic',           label: 'Logic',           color: 'bg-blue-500',   description: 'Propositional and predicate logic proofs',        icon: '🧠', masteryTitle: 'Logic Master' },
  { id: 'booleans',        label: 'Booleans',        color: 'bg-amber-500',  description: 'Boolean algebra and decidable properties',        icon: '🔘', masteryTitle: 'Boolean Boss' },
  { id: 'induction',       label: 'Induction',       color: 'bg-purple-500', description: 'Mathematical and structural induction',            icon: '🔄', masteryTitle: 'Induction Expert' },
  { id: 'lists',           label: 'Lists',           color: 'bg-emerald-500', description: 'Proofs about list operations',                    icon: '📋', masteryTitle: 'List Wrangler', masteryId: 'list-master' },
  { id: 'arithmetic',      label: 'Arithmetic',      color: 'bg-orange-500', description: 'Number theory and arithmetic proofs',               icon: '🔢', masteryTitle: 'Number Cruncher' },
  { id: 'data-structures', label: 'Data Structures', color: 'bg-pink-500',   description: 'Trees, BSTs, and recursive data types',            icon: '🌳', masteryTitle: 'Tree Climber' },
  { id: 'relations',       label: 'Relations',       color: 'bg-cyan-500',   description: 'Ordering, equality, and relational proofs',        icon: '🔗', masteryTitle: 'Relation Builder' },

  // Applied domains
  { id: 'biology',         label: 'Biology',         color: 'bg-lime-500',   description: 'DNA, cell division, and molecular proofs',         icon: '🧬', masteryTitle: 'Bio Prover' },
  { id: 'aviation',        label: 'Aviation',        color: 'bg-sky-500',    description: 'Flight safety, clearance, and altitude proofs',    icon: '✈️', masteryTitle: 'Flight Verified' },
  { id: 'transportation',  label: 'Transportation',  color: 'bg-rose-500',   description: 'Traffic systems, routes, and fleet proofs',        icon: '🚦', masteryTitle: 'Route Master' },
  { id: 'medicine',        label: 'Medicine',        color: 'bg-red-500',    description: 'Triage, dosage, and diagnostic reasoning',         icon: '⚕️', masteryTitle: 'Medical Logician' },
  { id: 'engineering',     label: 'Engineering',     color: 'bg-indigo-500', description: 'Circuits, loads, and material properties',         icon: '⚙️', masteryTitle: 'Engineer Proven' },
  { id: 'logistics',       label: 'Logistics',       color: 'bg-teal-500',   description: 'Inventory, shipping, and supply chain proofs',     icon: '📦', masteryTitle: 'Supply Chain Sage' },
] as const;

/* ============================================================================
 * Derived Types and Lookups
 * ========================================================================= */

/** Union type of all valid category identifiers, derived from the registry. */
export type Category = (typeof CATEGORIES)[number]['id'];

/** Ordered array of category IDs (same order as CATEGORIES). */
export const ALL_CATEGORY_IDS = CATEGORIES.map((c) => c.id) as Category[];

/** Human-readable labels keyed by category ID. */
export const CATEGORY_LABELS: Record<Category, string> = Object.fromEntries(
  CATEGORIES.map((c) => [c.id, c.label])
) as Record<Category, string>;

/** Tailwind background color classes keyed by category ID. */
export const CATEGORY_COLORS: Record<Category, string> = Object.fromEntries(
  CATEGORIES.map((c) => [c.id, c.color])
) as Record<Category, string>;

/** One-line descriptions keyed by category ID (used on the home page). */
export const CATEGORY_DESCRIPTIONS: Record<Category, string> = Object.fromEntries(
  CATEGORIES.map((c) => [c.id, c.description])
) as Record<Category, string>;
