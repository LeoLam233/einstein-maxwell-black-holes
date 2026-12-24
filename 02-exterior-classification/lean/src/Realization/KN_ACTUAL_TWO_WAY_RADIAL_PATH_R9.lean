import TOD2_REALIZATION_KN_ACTUAL_RADIAL_PATH_RATE
import TOD2_REALIZATION_KN_ACTUAL_GLOBAL_AXIAL_ROTATION

/-! A true radial/axial path makes every exterior point
communicate with a prescribed outer radial level. Reversing
which endpoint is called r₀ gives the opposite communication
using a positive same physical time direction. -/
namespace EMClassification.KNConverse
open Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section
set_option autoImplicit false

theorem kn_actual_rotating_axis_square_fixed (a:ℝ) (n:Spatial) :
    actualAxisSquare (knActualAxialRotation a n)=actualAxisSquare n := by
  unfold actualAxisSquare
  simp [knActualAxialRotation]
  nlinarith only [Real.sin_sq_add_cos_sq a,
    congrArg (fun z:ℝ=>z*(n 0)^2) (Real.sin_sq_add_cos_sq a),
    congrArg (fun z:ℝ=>z*(n 1)^2) (Real.sin_sq_add_cos_sq a)]

theorem kn_actual_axis_rotated_component_derivative
    (θ:ℝ→ℝ) (t w:ℝ) (H:HasDerivAt θ w t) (n:Spatial) (i:Fin 3) :
    HasDerivAt (fun u=>knActualAxialRotation (θ u) n i)
      (w*actualAxisTangent (knActualAxialRotation (θ t) n) i) t := by
  have C := (Real.hasDerivAt_cos (θ t)).comp t H
  have S := (Real.hasDerivAt_sin (θ t)).comp t H
  fin_cases i
  · convert (C.mul_const (n 0)).sub (S.mul_const (n 1)) using 1
    · funext u
      rfl
    · change w*(-(Real.sin (θ t)*n 0+Real.cos (θ t)*n 1))=_
      ring
  · convert (S.mul_const (n 0)).add (C.mul_const (n 1)) using 1
    · funext u
      rfl
    · change w*(Real.cos (θ t)*n 0-Real.sin (θ t)*n 1)=_
      ring
  · simpa [knActualAxialRotation,actualAxisTangent] using (hasDerivAt_const t (n 2))

set_option maxHeartbeats 1300000 in
theorem kn_actual_two_way_radial_model_path
    (P:Parameters) (r₀ r₁:ℝ) (h₀:outer P<r₀) (h₁:outer P<r₁)
    (n₀:KNUnitDirection) :
    ∃C>0,∃n:ℝ→KNUnitDirection,Continuous n ∧ n 0=n₀ ∧
    ∀t∈Icc (0:ℝ) 1,
    let r := r₀+t*(r₁-r₀)
    let w := C*horizonShift P r (actualAxisSquare (n t).val)
    outer P<r ∧
    (∀i:Fin 3,HasDerivAt (fun u=>(n u).val i) (w*actualAxisTangent (n t).val i) t) ∧
    actualKNAmbientSphereSquare P r C (r₁-r₀) (n t).val
      (fun i=>w*actualAxisTangent (n t).val i)<0 := by
  let l := min r₀ r₁
  let u := max r₀ r₁
  let R := knActualRadialPathRadius r₀ r₁
  let s := actualAxisSquare n₀.val
  have L : outer P<l := lt_min h₀ h₁
  have U : l≤u := (min_le_left _ _).trans (le_max_left _ _)
  have Rs (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : R t∈Icc l u :=
    kn_actual_radial_path_radius_in_Icc r₀ r₁ t ht
  have Sq (N:KNUnitDirection) : actualSphereSquare N.val=1 := by
    have Z := N.property
    unfold spatialDot at Z
    rw [Fin.sum_univ_three] at Z
    simpa only [actualSphereSquare,pow_two] using Z
  have s0 : 0≤s := by unfold s actualAxisSquare;positivity
  have s1 : s≤1 := by unfold s actualAxisSquare;have A:=Sq n₀;unfold actualSphereSquare at A;nlinarith only [A,sq_nonneg (n₀.val 2)]
  obtain ⟨C,Cp,TC⟩ := kn_actual_radial_annulus_has_uniform_two_way_clock P l u |r₁-r₀| L U (abs_nonneg _)
  obtain ⟨θ,θc,θ0,θd⟩ := kn_actual_radial_path_phase_exists P r₀ r₁ C s L s0 s1
  let n := fun t=>knRotateUnitDirection (θ t) n₀
  have nC : Continuous n := kn_actual_unit_direction_rotation_continuous.comp (θc.prodMk continuous_const)
  have nZ : n 0=n₀ := by
    change knRotateUnitDirection (θ 0) n₀=n₀
    rw [θ0,kn_actual_unit_direction_rotation_zero]
  refine ⟨C,Cp,n,nC,nZ,?_⟩
  intro t ht
  dsimp only
  have V : actualAxisSquare (n t).val=s := kn_actual_rotating_axis_square_fixed _ _
  change outer P<R t ∧ _ ∧ _
  refine ⟨L.trans_le (Rs t ht).1,?_,?_⟩
  · intro i
    let w := C*horizonShift P (R t) s
    have Dn := kn_actual_axis_rotated_component_derivative θ t w (θd t ht) n₀.val i
    change HasDerivAt (fun u=>(n u).val i) (w*actualAxisTangent (n t).val i) t at Dn
    change HasDerivAt (fun u=>(n u).val i)
      ((C*horizonShift P (R t) (actualAxisSquare (n t).val))*actualAxisTangent (n t).val i) t
    rwa [V]
  · let c := horizonShift P (R t) (actualAxisSquare (n t).val)
    let k := actualAxisTangent (n t).val
    change actualKNAmbientSphereSquare P (R t) C (r₁-r₀) (n t).val (fun i=>C*c*k i)<0
    have N : (fun i=>C*c*k i)=(fun i=>c*C*k i) := by
      funext i
      rw [mul_comm C c]
    rw [N]
    exact TC (R t) (Rs t ht) (n t).val (Sq (n t)) (r₁-r₀) le_rfl

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_axis_rotated_component_derivative
#print axioms EMClassification.KNConverse.kn_actual_two_way_radial_model_path