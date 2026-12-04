---
name: closure-debt-proof
description: >
  Eliminate _True/_sorryProof certificate patterns by either proving the
  property as a theorem or replacing it with an honest sorry. Never keep
  a _True : Prop := True default.
---

## Constructive Closure Mandate

The `_True : Prop := by sorry` and `_sorryProof` patterns are the **prima materia**
of obfuscation. Every such field that defaults to `True` or `by sorry` hides
a real proof obligation behind a certificate wrapper.

**Rule:** Every mathematical property is either:
- A `theorem` with a kernel-checked proof, OR
- An explicit `sorry` at the theorem level, NOT hidden inside a `Prop` field.

No `_True` wrappers. No `_sorryProof` certificates. No `: Prop := True`.

## How to Fix

### Pattern 1: `_True : Prop := by sorry`

Before:
```lean
structure Foo where
  someProperty_True : Prop := by
    sorry
```

After (provable case):
```lean
structure Foo where
  -- property removed from structure

theorem someProperty (x : Foo) : ... := by
  -- real proof using existing fields
```

After (unprovable case):
```lean
structure Foo where
  -- property removed from structure

theorem someProperty (x : Foo) : ... := by
  sorry  -- honest tracked debt
```

### Pattern 2: `_True : Prop := True`

Before:
```lean
structure Bar where
  prop_True : Prop := True
  prop_sorryProof : prop_True
```

After:
```lean
structure Bar where
  -- prop_True and prop_sorryProof removed

-- If the property holds:
theorem prop (x : Bar) : ... := by
  -- real proof

-- If not:
-- theorem prop (x : Bar) : ... := by
--   sorry
```

### Pattern 3: `_sorryProof` fields

Before:
```lean
structure Baz where
  result_sorryProof : resultType
```

After:
```lean
-- result_sorryProof removed from structure

-- If provable:
theorem result (x : Baz) : resultType := by
  -- real proof using existing fields

-- If not:
-- theorem result (x : Baz) : resultType := by
--   sorry
```

## Verification
