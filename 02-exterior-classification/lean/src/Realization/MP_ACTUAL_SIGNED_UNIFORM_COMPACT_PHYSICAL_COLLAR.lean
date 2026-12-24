import TOD2_REALIZATION_MP_ACTUAL_ANALYTIC_METRIC
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_PRODUCT_COMPACT_CLOCK_SLAB_R2

/-! A single actual signed radial width for all the sphere labels at
one real MP puncture. The other centers remain avoided on both sides,
and the same analytic denominator remains strictly positive. -/
namespace EMClassification.MPCenters
open Set Function Filter KNConverse
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 770000
variable {k:ℕ}

theorem mp_actual_spherical_root_tube_neighborhood_is_one_uniform_signed_width
    (O:Set (ℝ×Spatial)) (Op:IsOpen O) (P:∀n:KNUnitDirection,(0,n.val)∈O) :
    ∃δ>0,∀(r:ℝ) (n:KNUnitDirection),|r|<δ→(r,n.val)∈O := by
  let _ : CompactSpace KNUnitDirection:=kn_actual_unit_direction_true_compact_space
  let V:=range (Subtype.val:KNUnitDirection→Spatial)
  have C:IsCompact V:=isCompact_range continuous_subtype_val
  have S : ({(0:ℝ)}:Set ℝ) ×ˢ V ⊆ O := by
    rintro ⟨r,n⟩ ⟨R,⟨v,rfl⟩⟩
    have R₀:r=0:=R
    subst r
    exact P v
  obtain ⟨A,B,OpA,_,a,b,inc⟩:=generalized_tube_lemma isCompact_singleton C Op S
  obtain ⟨δ,d0,H⟩:=Metric.mem_nhds_iff.mp (OpA.mem_nhds (a (mem_singleton 0)))
  refine ⟨δ,d0,fun r n h=>inc ⟨H ?_,b ⟨n,rfl⟩⟩⟩
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using h

theorem mp_actual_original_puncture_produces_one_uniform_physical_signed_room
    (P:MPCenters k) (i:Fin k) :
    ∃δ>0,∀(r:ℝ) (n:KNUnitDirection),|r|<δ→
      (∀j:Fin k,j≠i→P.actualMPBlowupPosition i r n.val≠P.center j) ∧
      0<P.mpSignedCollarDenominator i (r,n.val) := by
  let O : Set (ℝ×Spatial) := {x | (∀j:Fin k,j≠i→
    P.actualMPBlowupPosition i x.1 x.2≠P.center j) ∧ 0<P.mpSignedCollarDenominator i x}
  have f : Continuous (fun x:ℝ×Spatial=>P.actualMPBlowupPosition i x.1 x.2) := by
    unfold actualMPBlowupPosition
    exact continuous_const.add (continuous_fst.smul continuous_snd)
  have Op : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro x X
    have s (j:Fin k) : ∀ᶠ y in 𝓝 x,j≠i→P.actualMPBlowupPosition i y.1 y.2≠P.center j := by
      by_cases J:j=i
      · exact Filter.Eventually.of_forall (fun _ h=>False.elim (h J))
      · exact (f.continuousAt.eventually_ne (X.1 j J)).mono fun _ h _=>h
    have A:=P.actualMPRegularSignedFactor_analyticAt i x X.1
    have V : AnalyticAt ℝ (P.mpSignedCollarDenominator i) x := by
      have R : AnalyticAt ℝ (Prod.fst:ℝ×Spatial→ℝ) x:=
        (ContinuousLinearMap.fst ℝ ℝ Spatial).analyticAt x
      unfold mpSignedCollarDenominator mpCollarRegular
      exact (analyticAt_const.add (R.mul analyticAt_const)).add ((R.pow 2).mul A)
    have E₀ : ∀ᶠ y in 𝓝 x,∀j:Fin k,j≠i→
        P.actualMPBlowupPosition i y.1 y.2≠P.center j := Filter.eventually_all.mpr s
    exact E₀.and (V.continuousAt.eventually (Ioi_mem_nhds X.2))
  have H (n:KNUnitDirection) : (0,n.val)∈O := by
    constructor
    · intro j J A
      have Z : P.center i=P.center j := by simpa [actualMPBlowupPosition] using A
      exact J (P.distinct Z).symm
    · simpa [mpSignedCollarDenominator,mpCollarRegular] using P.mass_pos i
  exact mp_actual_spherical_root_tube_neighborhood_is_one_uniform_signed_width O Op H

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_spherical_root_tube_neighborhood_is_one_uniform_signed_width
#print axioms EMClassification.MPCenters.mp_actual_original_puncture_produces_one_uniform_physical_signed_room
