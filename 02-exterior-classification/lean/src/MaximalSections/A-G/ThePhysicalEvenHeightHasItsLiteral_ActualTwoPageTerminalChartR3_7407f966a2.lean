import C30RTod5EverySignedTerminalCoordinateReadsItsOriginalOrbitsLiteralLogarithmAndAngleOnBothPhysicalPages

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
variable {Q I:Type*}[TopologicalSpace Q][Fintype I]{Y J:I→Type*}[∀i,TopologicalSpace (Y i)]
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

set_option maxHeartbeats 0 in
/-- The very same physical two-page barrier height is smooth even
through its genuine artificial join. The signed coordinate formula
holds on the entire original terminal chart, not only on one page or
along one radius. -/
theorem c30rTod5_the_whole_original_signed_terminal_chart_reads_its_own_even_barrier_height_through_the_join
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(c b:I→ℝ)
    (p:I→OpenPartialHomeomorph ℝ ℝ)(θ:∀i,J i→OpenPartialHomeomorph (Y i) E)
    {φ:I→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
    (L:(ℝ×E)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,J i) E)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (read:∀j q,q∈(A.terminal j).source→
      ((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
    (j:Σi,J i)(l R:ℝ)(lp:0<l)(rR:Real.exp (-(b j.1))<R)
    (pS:(p j.1).source=Ioi (b j.1))
    (phys:∀s,p j.1 s=l*(Real.exp (-s)-Real.exp (-(c j.1))))
    (h:ℝ→ℝ)(hC:ContDiffOn ℝ ∞ h (Ioo (-R) R))(even:∀s∈Ioo (-R) R,h (-s)=h s):
    let K:=c30rTod5SameOriginalCut e c
    let d:K→ℝ:=D.radius∘Subtype.val
    let C:=A.closedWrittenDoubleCover.repackNative L
    let U:ActualFillingDouble d→ℝ:=fun x=>h (Real.exp (-((e j.1) x.val.2.val).1)-Real.exp (-(c j.1)))
    let read:SpaceModel→ℝ:=fun y=>(L.symm y).1/l
    (∀y∈(C.chart (.inr j)).target,read y∈Ioo (-R) R ∧
      U ((C.chart (.inr j)).symm y)=h (read y)) ∧
      ContDiffOn ℝ ∞ (U∘(C.chart (.inr j)).symm) (C.chart (.inr j)).target :=by
  intro K d C U ν
  let i:ActualFillingWrittenDoubleIndex Q (Σi,J i):=.inr j
  have rr(y:SpaceModel)(Y:y∈(C.chart i).target):ν y∈Ioo (-R) R ∧
      U ((C.chart i).symm y)=h (ν y):=by
    let z:=L.symm y
    have Z:L z∈(C.chart i).target:=by rw [L.apply_symm_apply];exact Y
    obtain ⟨r_,ab,ang,eq,inv,late⟩:=
      c30rTod5_the_same_signed_terminal_inverse_reads_its_actual_old_orbit_using_exactly_its_own_log_and_angle_columns
        e c p θ D L A dom read j z Z
    let x:ActualFillingDouble d:=(C.chart i).symm y
    let s:=((e j.1) x.val.2.val).1
    have sr:s=(p j.1).symm |z.1|:=by
      change ((e j.1) ((C.chart i).symm y).val.2.val).1=_
      have h:=congrArg Prod.fst eq
      rw [show L z=y from L.apply_symm_apply y] at h
      exact h
    have early:b j.1<s:=by
      rw [sr]
      have f: (p j.1).symm |z.1| ∈ (p j.1).source:=(p j.1).map_target ab
      rw [pS] at f
      exact f
    have pz:p j.1 s=|z.1|:=sr ▸ (p j.1).right_inv ab
    have abs:|ν y|=Real.exp (-s)-Real.exp (-(c j.1)):=by
      change |z.1/l|=_
      rw [abs_div,abs_of_pos lp,←pz,phys,mul_div_cancel_left₀ _ lp.ne']
    have hr:|ν y|<R:=by
      rw [abs]
      have a:=Real.exp_lt_exp.mpr (neg_lt_neg early)
      have bp:=Real.exp_pos (-(c j.1))
      linarith only [a,bp,rR]
    have Rw:ν y∈Ioo (-R) R:=abs_lt.mp hr
    refine ⟨Rw,?_⟩
    change h (Real.exp (-s)-Real.exp (-(c j.1)))=_
    rw [←abs]
    by_cases hq:0≤ν y
    · rw [abs_of_nonneg hq]
    · rw [abs_of_nonpos (le_of_not_ge hq),even _ Rw]
  refine ⟨rr,?_⟩
  have νs:ContDiff ℝ ∞ ν:=
    (contDiff_fst.comp L.symm.contDiff).div_const _
  exact (hC.comp νs.contDiffOn (fun y hy=>(rr y hy).1)).congr (fun y h=>(rr y h).2)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_whole_original_signed_terminal_chart_reads_its_own_even_barrier_height_through_the_join
