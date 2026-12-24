import GEODESIC_ACTUAL_CHART_CONE_R2
import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The auxiliary positive form is obtained by reflecting the
timelike component of the same physical metric, without normalizing
the observer by a separate choice of square root. -/
def horizon_auxiliary_observer_form (B : ChartBilinear) (V : SpaceTimeModel) : ChartBilinear :=
  B - (2/(B V V)) • (B V).smulRight (B V)

theorem horizon_auxiliary_observer_form_apply
    (B : ChartBilinear) (V u v : SpaceTimeModel) :
    horizon_auxiliary_observer_form B V u v = B u v-(2/(B V V))*B V u*B V v := by
  change B u v-(2/(B V V)) * (B V u * B V v) = _
  ring

/-- The original Lorentz cone supplies strict positive definiteness
of the auxiliary form. In particular no null orthogonal vector is
lost at the positive-direction compactification. -/
theorem horizon_auxiliary_observer_form_pos
    {G : Cov2} {O : Set SpaceTimeModel} {V : SpaceTimeModel → SpaceTimeModel}
    (C : ChartCone G O V) {x : SpaceTimeModel} (hx : x ∈ O)
    (u : SpaceTimeModel) (hu : u ≠ 0) :
    0 < horizon_auxiliary_observer_form (chartB G x) (V x) u u := by
  let B := chartB G x
  let v := V x
  let k := B v v
  let r := B v u/k
  let w := u-r • v
  have hk : k < 0 := C.time x hx
  have hv : v ≠ 0 := by intro h; simp [k,h] at hk
  have hR : r*k = B v u := div_mul_cancel₀ _ hk.ne
  have hW : B v w = 0 := by
    simp only [w,map_sub,map_smul,smul_eq_mul,show B v v = k from rfl,hR,sub_self]
  have hSym := (C.metric x hx).2.2
  have hW' : B w v = 0 := (hSym w v).trans hW
  have hPos : 0 ≤ B w w := C.perp x hx v w hv hk.le hW
  have hStr (hn : w ≠ 0) : 0 < B w w := by
    exact lt_of_le_of_ne hPos (fun hz => (C.pair_ne_zero hx hn hz.ge hk) hW')
  have hU : u = w+r • v := (sub_add_cancel _ _).symm
  have he : horizon_auxiliary_observer_form B v u u = B w w-r^2*k := by
    rw [horizon_auxiliary_observer_form_apply]
    have hRead : B (w+r • v) (w+r • v) = B w w+r^2*k := by
      simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,hW,hW',mul_zero,zero_add,add_zero]
      change B w w + r * (r*k) = _
      ring
    rw [show B u u = B w w+r^2*k from (congrArg (fun z => B z z) hU).trans hRead,← hR]
    change B w w+r^2*k-2/k*(r*k)*(r*k) = _
    field_simp [hk.ne]
    ring
  change 0 < horizon_auxiliary_observer_form B v u u
  rw [he]
  by_cases hw : w = 0
  · have hr : r ≠ 0 := by intro hr; exact hu (hU.trans (by rw [hw,hr,zero_smul,zero_add]))
    simp only [hw,map_zero,zero_sub]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hr) hk)
  exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hk.le) (hStr hw))


theorem horizon_auxiliary_observer_form_same_tensor
    (B B' : ChartBilinear) (J : SpaceTimeModel →L[ℝ] SpaceTimeModel)
    (V : SpaceTimeModel) (hB : ∀ u v, B' (J u) (J v) = B u v) (u v : SpaceTimeModel) :
    horizon_auxiliary_observer_form B' (J V) (J u) (J v) = horizon_auxiliary_observer_form B V u v := by
  simp only [horizon_auxiliary_observer_form_apply,hB]

end
end EMClassification
#print axioms EMClassification.horizon_auxiliary_observer_form_apply
#print axioms EMClassification.horizon_auxiliary_observer_form_pos

#print axioms EMClassification.horizon_auxiliary_observer_form_same_tensor
