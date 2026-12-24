import C30RTod5EveryTrueOriginalLateBarrierPointIsInItsOwnPureCapClosedActiveBandOrUnmodifiedCollarUsingTheSameSignedCharts
import C30RTod5TheActualHarmonicOuterRadiusIdentifiesAllThreeRimRegionsAndTheTwoPageCutoffWeightR2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
variable {Q I J E:Type*}[TopologicalSpace Q][NormedAddCommGroup E][NormedSpace ℝ E]
  {Y:I→Type*}[∀i,TopologicalSpace (Y i)]

/-- The three actual regions of the physical filled far end can be
selected by the genuine harmonic Cartesian radius, and the chosen
cutoff in that same filling is precisely its original gap profile. -/
theorem c30rTod5_every_actual_outer_harmonic_point_of_the_same_physical_cut_is_assigned_its_literal_cartesian_region_on_either_signed_page
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(i:I)
    (k:OpenPartialHomeomorph Q SpaceModel)
    (read:∀x∈(e i).source,(e i x).1=Real.log ‖k x‖)
    (c:I→ℝ){φ:I→ℝ→ℝ}(X:C30RTod5SamePhysicalCutRadius e c φ)
    (L:(ℝ×E)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q J E)
    (R:C30RTod5ActualSameTruncationShellRoster A L I)
    (side:R.side i=Subtype.val ⁻¹' (e i).source)
    (g:ℝ)(gp:0<g)
    (gap:∀s,φ i s=g*(Real.exp (c i)-Real.exp s))
    (x:ActualFillingDouble (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q))):
    let q:=x.val.2.val
    let d:=X.radius q
    let r:=‖k q‖
    let ε:=Real.exp (c i)/3
    q∈(e i).source→0<r→2*g*ε<1→
    R.lo i=g*ε→R.hi i=2*g*ε→
    ((r<ε ∧ x.val.2∉R.baseClosed ∧ ∃a,x∈R.physicalRoom (.original a)) ∨
     (r∈Icc ε (2*ε) ∧ ∃j a,R.label j=i ∧ x∈R.physicalRoom (.switch j a)) ∨
     (2*ε<r ∧ ∃j,R.label j=i ∧ x∈R.physicalRoom (.cap j))) ∧
    c30rTod5ActualRadialFillCutoff (R.lo i) (R.hi i) d=Real.smoothTransition ((r-ε)/ε) ∧
    d=min 1 (g*(3*ε-r)):=by
  intro q d r ε src rp small lo hi
  have ep:0<ε:=by dsimp only [ε];positivity
  have sc:(e i q).1≤c i:=le_of_not_gt (fun g=>x.val.2.property (mem_iUnion.mpr ⟨i,src,g⟩))
  have own:r≤3*ε:=by
    have h:=Real.exp_le_exp.mpr sc
    rw [read q src,Real.exp_log rp] at h
    change r≤3* (Real.exp (c i)/3)
    linarith
  have φEq:φ i ((e i q).1)=g*(3*ε-r):=by
    rw [gap,read q src,Real.exp_log rp]
    change g*(Real.exp (c i)-r)=g*(3*(Real.exp (c i)/3)-r)
    ring
  have dEq:d=min 1 (g*(3*ε-r)):=by
    rw [show d=X.radius q from rfl,X.exactClippedRadius i q src,φEq,
      max_eq_right (mul_nonneg gp.le (sub_nonneg.mpr own))]
  obtain ⟨pure,active,raw,cut⟩:=
    c30rTod5_the_true_outer_regions_and_their_cutoff_weight_use_the_same_literal_harmonic_radius r ε g d ep gp small own dEq
  have footprint:x.val.2∈R.side i:=side.symm ▸ src
  have xD:(X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) x.val.2=d:=rfl
  refine ⟨?_,by rw [lo,hi];exact cut,dEq⟩
  rcases c30rTod5_each_original_filled_end_point_has_one_of_its_same_pure_cap_closed_active_or_unmodified_actual_chart_rooms R i x footprint with
    ⟨h,J⟩ | ⟨low,high,J⟩ | ⟨h,B,J⟩
  · rw [xD,lo] at h
    exact Or.inr (Or.inr ⟨pure.mp h,J⟩)
  · rw [xD,lo] at low
    rw [xD,hi] at high
    exact Or.inr (Or.inl ⟨active.mp ⟨low,high⟩,J⟩)
  · rw [xD,hi] at h
    exact Or.inl ⟨raw.mp h,B,J⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_actual_outer_harmonic_point_of_the_same_physical_cut_is_assigned_its_literal_cartesian_region_on_either_signed_page
