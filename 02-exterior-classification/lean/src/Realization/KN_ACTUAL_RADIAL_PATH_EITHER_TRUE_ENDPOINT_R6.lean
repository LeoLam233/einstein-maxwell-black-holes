import TOD2_REALIZATION_KN_ACTUAL_AXIAL_CURVE_REANCHOR_R3

/-! Anchor the true rotating sphere trajectory at either end
of the same original radial interval, retaining positive
stationary time velocity in both directions. -/
namespace EMClassification.KNConverse
open Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1300000 in
theorem kn_actual_two_way_radial_model_path_anchored_at_either_end
    (P:Parameters) (r₀ r₁ a:ℝ) (h₀:outer P<r₀) (h₁:outer P<r₁)
    (n₀:KNUnitDirection) :
    ∃C>0,∃n:ℝ→KNUnitDirection,Continuous n ∧ n a=n₀ ∧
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
  obtain ⟨θ,θc,_θ0,θd⟩ := kn_actual_radial_path_phase_exists P r₀ r₁ C s L s0 s1
  let w := fun t:ℝ=>C*horizonShift P (R t) s
  have d : ∀t∈Icc (0:ℝ) 1,HasDerivAt θ (w t) t := θd
  obtain ⟨n,nC,nZ,nS,nD⟩:=kn_actual_anchored_axial_curve_has_same_native_first_jet
    θ w a n₀ θc (Icc (0:ℝ) 1) d
  refine ⟨C,Cp,n,nC,nZ,?_⟩
  intro t ht
  dsimp only
  have V : actualAxisSquare (n t).val=s := nS t
  change outer P<R t ∧ _ ∧ _
  refine ⟨L.trans_le (Rs t ht).1,?_,?_⟩
  · intro i
    have Dn := nD t ht i
    change HasDerivAt (fun u=>(n u).val i)
      ((C*horizonShift P (R t) (actualAxisSquare (n t).val))*actualAxisTangent (n t).val i) t
    rw [V]
    exact Dn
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
#print axioms EMClassification.KNConverse.kn_actual_two_way_radial_model_path_anchored_at_either_end
