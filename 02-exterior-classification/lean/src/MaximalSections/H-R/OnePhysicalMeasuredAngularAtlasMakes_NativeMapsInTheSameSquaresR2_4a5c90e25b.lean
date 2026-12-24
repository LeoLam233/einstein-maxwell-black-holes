import C30RTod5TheSameOriginalMeasuredAngularChartsHaveOneFiniteCompactPhysicalPartitionInTheirOwnExactAffineUnitSquaresR2
import C30RTod5OneActualAngularMetricAreaChartWithItsExactAffineSquarePaysBothLiteralOriginalHilbertReturnsR3
import C30RTod5TheSameTrueFiniteAngularPartitionReconstructsEveryPhysicalScalarThroughItsPaidLocalL2ReturnsR4

namespace EMClassification.Tod4
open Set Function Filter MeasureTheory Topology
open scoped ENNReal Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "IE" => 𝓘(ℝ,LabelPlane)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "ν" => actualNHScreenSquareMeasure 0 0
local notation "J" => actualNHScreenSquare 0 0
local notation "K" => (Set.prod (Icc (0:ℝ) 1) (Icc (0:ℝ) 1))

variable {Y:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]

structure C30RTod5MeasuredTrialSquare (B:ActualOriginalAngleMetricAtlas Y) (μ:Measure Y) (i:Y) where
  e : OpenPartialHomeomorph Y Ω
  scale : ℝ
  scalePos : 0<scale
  source : e.source=(B.chart i).source
  box : K⊆e.target
  affine : ∀y∈e.source,B.chart i y=c30rTod5WriteSameProductAngle
    (c30rTod5ReadSameProductAngle (B.chart i i)+scale • (e y-((1/2:ℝ),(1/2:ℝ))))
  forward : ContMDiffOn I₂ I₂ ∞ e e.source
  inverse : ContMDiffOn I₂ I₂ ∞ e.symm e.target
  q : Y→Ω
  back : Ω→Y
  V : Set Y
  density : Ω→ℝ
  localize : Lp ℝ 2 μ→L[ℝ]Lp ℝ 2 ν
  restore : Lp ℝ 2 ν→L[ℝ]Lp ℝ 2 μ
  qm : Measurable q
  bm : Measurable back
  vm : MeasurableSet V
  openNative : V=e.source∩e ⁻¹' J
  qRead : ∀y∈e.source,q y=e y
  bRead : ∀z∈e.target,back z=e.symm z
  densityRead : ∀z,density z=scale^2*B.realDensity i (c30rTod5WriteSameProductAngle
    (c30rTod5ReadSameProductAngle (B.chart i i)+scale • (z-((1/2:ℝ),(1/2:ℝ)))))
  densityCont : ContinuousOn density K
  densityPos : ∀z∈K,0<density z
  qPreserve : Measure.QuasiMeasurePreserving q (μ.restrict V) ν
  bPreserve : Measure.QuasiMeasurePreserving back ν (μ.restrict V)
  localRead : ∀u,(localize u:Ω→ℝ)=ᵐ[ν] fun z=>u (back z)
  originalRead : ∀u,(restore u:Y→ℝ)=ᵐ[μ] V.indicator (fun x=>u (q x))

/-- The finite partition for the degenerate energy argument is produced
on its own given measured physical angle carrier. Every patch retains
the same exact two-way measured coordinates and the literal L² return;
their finite sum reconstructs the original scalar itself. -/
theorem c30rTod5_the_actual_measured_angle_family_has_a_finite_native_square_partition_with_its_own_original_L2_reconstruction
    (B:ActualOriginalAngleMetricAtlas Y)(μ:Measure Y)
    (measure:∀i,μ.restrict (B.chart i).source=(B.localMeasure i).restrict (B.chart i).source)
    (pos:∀i z,z∈(B.chart i).target→0<B.realDensity i z)
    (fw:∀i,ContMDiffOn I₂ IE ∞ (B.chart i) (B.chart i).source)
    (bk:∀i,ContMDiffOn IE I₂ ∞ (B.chart i).symm (B.chart i).target) :
    ∃ (N:Finset Y) (S:∀i:↥N,C30RTod5MeasuredTrialSquare B μ i.val)
      (χ:↥N→Y→ℝ) (loc:↥N→Lp ℝ 2 μ→Lp ℝ 2 ν),
      (∀i,ContMDiff I₂ I₁ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧ tsupport (χ i)⊆(S i).e.source ∧
        (S i).e '' tsupport (χ i)⊆Ioo (0:ℝ) 1×ˢIoo (0:ℝ) 1 ∧ ∀x,χ i x∈Icc (0:ℝ) 1) ∧
      (∀x,∑i,χ i x=1) ∧
      (∀i u,(loc i u:Ω→ℝ)=ᵐ[ν] fun z=>χ i ((S i).back z)*u ((S i).back z)) ∧
      (∀i u,‖loc i u‖≤‖(S i).localize‖*‖u‖) ∧
      ∀u,∑i,(S i).restore (loc i u)=u := by
  classical
  let H:LabelPlane≃ₜΩ:={
    toEquiv:={
      toFun:=c30rTod5ReadSameProductAngle
      invFun:=c30rTod5WriteSameProductAngle
      left_inv:=c30rTod5_write_read_same_product_angle
      right_inv:=c30rTod5_read_write_same_product_angle }
    continuous_toFun:=c30rTod5ReadSameProductAngle.continuous
    continuous_invFun:=c30rTod5WriteSameProductAngle.continuous }
  let p:=fun i:Y=>(B.chart i).trans H.toOpenPartialHomeomorph
  have src(i:Y):(p i).source=(B.chart i).source:=by simp [p]
  have rev(i:Y):(p i).target=H.symm ⁻¹' (B.chart i).target:=by simp [p,OpenPartialHomeomorph.trans_target]
  have readS:ContMDiff IE I₂ ∞ (H:LabelPlane→Ω):=c30rTod5ReadSameProductAngle.contDiff.contMDiff
  have writeS:ContMDiff I₂ IE ∞ (H.symm:Ω→LabelPlane):=c30rTod5WriteSameProductAngle.contDiff.contMDiff
  have pfw(i:Y):ContMDiffOn I₂ I₂ ∞ (p i) (p i).source:=by
    rw [src i]
    change ContMDiffOn I₂ I₂ ∞ ((H:LabelPlane→Ω)∘(B.chart i)) (B.chart i).source
    have rd:ContMDiffOn IE I₂ ∞ (H:LabelPlane→Ω) (univ:Set LabelPlane):=readS.contMDiffOn
    exact rd.comp (fw i) (fun z _=>mem_univ (B.chart i z))
  have pbk(i:Y):ContMDiffOn I₂ I₂ ∞ (p i).symm (p i).target:=by
    rw [rev i]
    change ContMDiffOn I₂ I₂ ∞ ((B.chart i).symm∘(H.symm:Ω→LabelPlane))
      (H.symm ⁻¹' (B.chart i).target)
    exact (bk i).comp writeS.contMDiffOn (fun _ h=>h)
  obtain ⟨e,a,χ,N,chart,cut,one⟩:=
    c30rTod5_each_given_original_two_way_native_angular_room_can_be_used_for_the_whole_finite_smooth_partition_after_one_affine_writing
      p (fun i=>by rw [src i];exact B.centered i) pfw pbk
  let I:=↥N
  have squares(i:I):∃ S:C30RTod5MeasuredTrialSquare B μ i.val,S.e=e i.val:=by
    let j:=i.val
    obtain ⟨ap,srcE,_,box,forwardAffine,_,es,eb⟩:=chart j
    have s:(e j).source=(B.chart j).source:=srcE.trans (src j)
    have same:∀y∈(e j).source,B.chart j y=c30rTod5WriteSameProductAngle
      (c30rTod5ReadSameProductAngle (B.chart j j)+a j • (e j y-((1/2:ℝ),(1/2:ℝ)))) := by
      intro y _
      have h := congrArg (H.symm:Ω→LabelPlane) (forwardAffine y)
      change H.symm (H (B.chart j y))=H.symm (H (B.chart j j)+a j • (e j y-((1/2:ℝ),(1/2:ℝ)))) at h
      rw [H.symm_apply_apply] at h
      exact h
    obtain ⟨q,b,V,ρ,L,R,qm,bm,vm,ve,qe,be,den,ρc,ρp,qp,bp,lr,rr⟩:=
      c30rTod5_one_measured_angular_chart_and_its_literal_affine_square_pay_both_original_L2_readers
        B μ measure j (e j) (a j) ap s box same (pos j)
    exact ⟨⟨e j,a j,ap,s,box,same,es,eb,q,b,V,ρ,L,R,qm,bm,vm,ve,qe,be,den,ρc,ρp,qp,bp,lr,rr⟩,rfl⟩
  let S:=fun i:I=>Classical.choose (squares i)
  have eq(i:I):(S i).e=e i.val:=(Classical.choose_spec (squares i))
  let χ' := fun i:I=>χ i.val
  have hχ(i:I):ContMDiff I₂ I₁ ∞ (χ' i) ∧ HasCompactSupport (χ' i) ∧ tsupport (χ' i)⊆(S i).e.source ∧
        (S i).e '' tsupport (χ' i)⊆Ioo (0:ℝ) 1×ˢIoo (0:ℝ) 1 ∧ ∀x,χ' i x∈Icc (0:ℝ) 1 := by
    rw [eq i]
    exact cut i.val i.property
  have part(x:Y):∑ i:I,χ' i x=1:=by
    exact (Finset.sum_attach N (fun j:Y=>χ j x)).trans (one x)
  have supports(i:I)(x:Y)(no:x∉(S i).V):χ' i x=0:=by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    apply no
    rw [(S i).openNative]
    have s: x∈(S i).e.source:=(hχ i).2.2.1 hx
    have c: (S i).e x∈Ioo (0:ℝ) 1×ˢIoo (0:ℝ) 1:=
      (hχ i).2.2.2.1 ⟨x,hx,rfl⟩
    exact ⟨s,⟨⟨c.1.1,by simpa using c.1.2.le⟩,⟨c.2.1,by simpa using c.2.2.le⟩⟩⟩
  have inv(i:I)(x:Y)(X:x∈(S i).V):(S i).back ((S i).q x)=x:=by
    rw [(S i).openNative] at X
    rw [(S i).qRead x X.1,(S i).bRead _ ((S i).e.map_source X.1),(S i).e.left_inv X.1]
  obtain ⟨loc,lv,lb,lp⟩:=
    c30rTod5_the_actual_finite_partition_of_one_measured_angle_carrier_has_its_exact_original_L2_patch_and_bounded_local_reads
      μ (fun i:I=>(S i).V) (fun i=>(S i).vm) (fun i=>(S i).q) (fun i=>(S i).back)
      inv χ' (fun i=>(hχ i).1.continuous.measurable) (fun i=>(hχ i).2.2.2.2)
      supports part (fun i=>(S i).qPreserve) (fun i=>(S i).bPreserve)
      (fun i=>(S i).localize) (fun i=>(S i).restore) (fun i=>(S i).localRead) (fun i=>(S i).originalRead)
  exact ⟨N,S,χ',loc,hχ,part,lv,lb,lp⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_measured_angle_family_has_a_finite_native_square_partition_with_its_own_original_L2_reconstruction