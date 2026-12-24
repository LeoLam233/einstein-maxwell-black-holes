import TOD2_REALIZATION_KN_ACTUAL_SPHERICAL_COLLARS_HAUSDORFF_R7

/-! True all-time stationary translations on the retained exterior
and both original signed collars, with the same outside and inside
point labels and the same generator in each time coordinate. -/
namespace EMClassification.KNConverse
open Set EMClassification.ConverseGlue
noncomputable section
set_option autoImplicit false

def knOriginalExteriorTimeShift (P:Parameters) (t:ℝ) (x:KNExteriorCarrier P) : KNExteriorCarrier P :=
  (x.1+t,x.2)

def knOriginalCollarTimeShift (lo hi t:ℝ)
    (x:KNSignedCollarCarrier lo hi) : KNSignedCollarCarrier lo hi :=
  (x.1+t,x.2)

theorem kn_actual_collar_time_shift_commutes_transition
    (P:Parameters) (s lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi)
    (t:ℝ) (c:KNSignedCollarCarrier lo hi) :
    knOriginalSphericalCollarTransition P s lo hi hl hh (knOriginalCollarTimeShift lo hi t c)=
    knOriginalExteriorTimeShift P t (knOriginalSphericalCollarTransition P s lo hi hl hh c) := by
  apply Prod.ext
  · change c.1+t-s*originalKNExteriorClockCorrection P c.2.1.val=
      c.1-s*originalKNExteriorClockCorrection P c.2.1.val+t
    ring
  · rfl

abbrev KNOriginalAttachedSignedSpace (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) :=
  Space (knOriginalAllSignedTransitions P lo hi hl hh)

def knOriginalAttachedStationaryShift
    (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) (t:ℝ) :
    KNOriginalAttachedSignedSpace P lo hi hl hh→KNOriginalAttachedSignedSpace P lo hi hl hh
  | Sum.inl x => Sum.inl (knOriginalExteriorTimeShift P t x)
  | Sum.inr ⟨i,⟨c,h⟩⟩ => Sum.inr ⟨i,⟨knOriginalCollarTimeShift lo hi t c,h⟩⟩

theorem kn_actual_glued_stationary_reads_exterior
    (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) (t:ℝ)
    (x:KNExteriorCarrier P) :
    knOriginalAttachedStationaryShift P lo hi hl hh t
      (exteriorIncl (knOriginalAllSignedTransitions P lo hi hl hh) x)=
    exteriorIncl (knOriginalAllSignedTransitions P lo hi hl hh) (knOriginalExteriorTimeShift P t x) := rfl

theorem kn_actual_glued_stationary_reads_each_true_collar
    (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) (t:ℝ) (i:Bool)
    (c:KNSignedCollarCarrier lo hi) :
    knOriginalAttachedStationaryShift P lo hi hl hh t
      (collarIncl (knOriginalAllSignedTransitions P lo hi hl hh) i c)=
    collarIncl (knOriginalAllSignedTransitions P lo hi hl hh) i (knOriginalCollarTimeShift lo hi t c) := by
  let E := knOriginalAllSignedTransitions P lo hi hl hh
  let d := knOriginalCollarTimeShift lo hi t c
  have D : d∈(E i).source ↔ c∈(E i).source := Iff.rfl
  by_cases h:c∈(E i).source
  · rw [collarIncl_agrees E i c h,collarIncl_agrees E i d (D.2 h),
      kn_actual_glued_stationary_reads_exterior]
    exact congrArg (exteriorIncl E) (kn_actual_collar_time_shift_commutes_transition P
      (knCollarSign i) lo hi hl hh t c).symm
  · rw [collarIncl_beyond E i c h,collarIncl_beyond E i d (fun hn=>h (D.1 hn))]
    rfl

theorem kn_actual_glued_stationary_all_real_group
    (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi)
    (t u:ℝ) (x:KNOriginalAttachedSignedSpace P lo hi hl hh) :
    let φ := knOriginalAttachedStationaryShift P lo hi hl hh
    φ 0 x=x ∧ φ t (φ u x)=φ (u+t) x := by
  obtain (a|⟨i,⟨b,h⟩⟩) := x
  · refine ⟨congrArg Sum.inl ?_,congrArg Sum.inl ?_⟩
    · simp [knOriginalExteriorTimeShift]
    · simp [knOriginalExteriorTimeShift,add_assoc]
  · constructor
    · have E : knOriginalCollarTimeShift lo hi 0 b=b := by
        rcases b with ⟨z,w⟩
        simp [knOriginalCollarTimeShift]
      apply congrArg Sum.inr
      exact (Sigma.mk.inj_iff.mpr ⟨rfl,heq_of_eq (Subtype.ext E)⟩)
    · have E : knOriginalCollarTimeShift lo hi t (knOriginalCollarTimeShift lo hi u b)=
          knOriginalCollarTimeShift lo hi (u+t) b := by
        rcases b with ⟨z,w⟩
        simp [knOriginalCollarTimeShift,add_assoc]
      apply congrArg Sum.inr
      exact (Sigma.mk.inj_iff.mpr ⟨rfl,heq_of_eq (Subtype.ext E)⟩)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_glued_stationary_reads_each_true_collar
#print axioms EMClassification.KNConverse.kn_actual_glued_stationary_all_real_group
