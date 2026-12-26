module

public import TwoArrivals.Model

/-!
# Two successive same-side arrivals in Newtonian six-body motion

The statement uses the trajectory and encounter definitions in
`TwoArrivals.Model`. The challenge imports only the mathematical model.
-/

@[expose] public section

namespace TwoArrivals

/-- The six-body same-side two-arrival event is null at jointly unbounded scales. -/
theorem null_of_two_same_side_arrivals : NullTheorem := by
  sorry

end TwoArrivals
