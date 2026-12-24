import C30RTod5TheActualSignedFilledEndHasOnlyItsTwoOriginalReferenceSpheresAsPossibleComparisonBoundary
import C30RTod5TheActualOriginalRoundedRindlerRadiusAndItsUnroundedPhysicalPowerInstallAnEvenStrictCurrentWithUniformCapHeightR3
import C30RTod5TheGenuineRoundedExtremeCapCarriesOneEvenStrictOriginalPowerHeightAndItsUniformCofinalScaleR1

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

variable {Q I:Type*}[TopologicalSpace Q]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]

set_option maxHeartbeats 0 in
/-- One actual comparison height covers the complete physical
two-page end. Its ordinary power expression uses the *unrounded*
radius of that same original labelled orbit. At the artificial join
and on every signed overlap it is literally the chosen smooth even
profile of the full signed physical gap; this equality is sharp
enough to replace the profile in an open germ without differentiating
an absolute value. Only the true original reference depth is a
boundary of the comparison. -/
theorem c30rTod5_the_same_original_end_height_is_one_even_physical_function_on_its_actual_entire_two_page_comparison_slab
    (B:ActualGraphNativeLogClockCollars Q I)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (read:∀i,(B.room i:Set Q)=(e i).source)
    (dep:∀i,B.depth i=fun q=>(e i q).1)
    (sep:Pairwise (Disjoint on (fun i=>(e i).source)))
    (c:I→ℝ)(φ:I→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius e c φ)
    (i:I)(a:ℝ)(lo:B.start i≤a)(ac:a<c i)
    (ℓ:ℝ)(lp:0<ℓ)
    (physical:∀s,φ i s=ℓ*(Real.exp (-s)-Real.exp (-c i)))
    (h:ℝ→ℝ)
    (u:ℝ)(ur:Real.exp (-a)<u)
    (hC:ContDiffOn ℝ ∞ h (Ioo (-u) u))
    (even:∀s∈Ioo (-u) u,h (-s)=h s):
    let K:=c30rTod5SameOriginalCut e c
    let d:K→ℝ:=X.radius∘Subtype.val
    let D:=ActualFillingDouble d
    let q:D→Q:=fun x=>x.val.2.val
    let C:Set D:={x|q x∈(e i).source ∧ a≤(e i (q x)).1}
    let r:D→ℝ:=fun x=>Real.exp (-(e i (q x)).1)
    let A:D→ℝ:=fun x=>h (r x-Real.exp (-c i))
    IsCompact C ∧ ContinuousOn A C ∧
    (∀x∈C,Real.exp (-c i)≤r x ∧ r x≤Real.exp (-a)) ∧
    (∀x∈C,x∈frontier C→A x=h (Real.exp (-a)-Real.exp (-c i)) ∧ 0<d x.val.2) ∧
    (∀x∈C,φ i ((e i (q x)).1)≤1→
      r x=Real.exp (-c i)+|x.val.1/ℓ| ∧ A x=h (x.val.1/ℓ)) := by
  intro K d D q C r A
  have pos:0<Real.exp (-c i):=Real.exp_pos _
  have up:0<u:=(Real.exp_pos _).trans ur
  have contq:Continuous q:=continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have sub:C⊆q ⁻¹' (e i).source:=fun _ hx=>hx.1
  have rc:ContinuousOn r C:=((Real.continuous_exp.comp continuous_neg).comp_continuousOn
    ((e i).continuousOn.fst.comp contq.continuousOn sub))
  have rr(x:D)(hx:x∈C):Real.exp (-c i)≤r x ∧ r x≤Real.exp (-a):=by
    have b:(e i (q x)).1≤c i:=le_of_not_gt (fun g=>x.val.2.property (mem_iUnion.mpr ⟨i,hx.1,g⟩))
    exact ⟨Real.exp_le_exp.mpr (neg_le_neg b),Real.exp_le_exp.mpr (neg_le_neg hx.2)⟩
  have gap(x:D)(hx:x∈C):r x-Real.exp (-c i)∈Ioo (-u) u:=by
    obtain ⟨L,U⟩:=rr x hx
    exact ⟨by linarith only [L,up],by linarith only [U,pos,ur]⟩
  have H:ContinuousOn A C:=hC.continuousOn.comp (rc.sub continuousOn_const) gap
  obtain ⟨cc,_,_,fr⟩:=
    c30rTod5_the_true_signed_comparison_slab_ends_only_on_its_own_original_reference_depth_never_on_its_join
      B e read dep sep c φ X i a lo ac
  refine ⟨cc,H,rr,?_,?_⟩
  · intro x hx f
    obtain ⟨R,Dp,-⟩:=fr x hx f
    refine ⟨?_,Dp⟩
    change h (Real.exp (-(e i (q x)).1)-Real.exp (-c i))=_
    rw [R]
  · intro x hx fit
    have P:0≤φ i ((e i (q x)).1):=by
      rw [physical]
      exact mul_nonneg lp.le (sub_nonneg.mpr (rr x hx).1)
    have ex:d x.val.2=φ i ((e i (q x)).1):=by
      change X.radius (q x)=_
      rw [X.exactClippedRadius i (q x) hx.1,max_eq_right P,min_eq_right fit]
    have absx:|x.val.1|=d x.val.2:=
      actualFillingDouble_abs_coordinate d (fun p=>(X.rangeRadius p.val).1) x
    have E:|x.val.1/ℓ|=r x-Real.exp (-c i):=by
      rw [abs_div,abs_of_pos lp,absx,ex,physical]
      change (ℓ*(r x-Real.exp (-c i)))/ℓ=_
      field_simp [lp.ne']
    refine ⟨by linarith only [E],?_⟩
    have n:|x.val.1/ℓ|<u:=E.symm ▸ (gap x hx).2
    have S:x.val.1/ℓ∈Ioo (-u) u:=abs_lt.mp n
    change h (r x-Real.exp (-c i))=_
    rw [←E]
    by_cases k:0≤x.val.1/ℓ
    · rw [abs_of_nonneg k]
    · rw [abs_of_nonpos (le_of_not_ge k),even _ S]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_end_height_is_one_even_physical_function_on_its_actual_entire_two_page_comparison_slab
