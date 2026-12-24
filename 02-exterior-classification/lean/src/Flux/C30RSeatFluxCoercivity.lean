import _native_ldh_flux_15.C30RSeatFluxOriginalWeak
import integration_tod3.SpinActualGrowingPhysicalBulkDefectBudget

/-! Uniform interior coercivity needs only the two continuous physical
scalars p and n and strict interior lapse. No smooth choice of measuring
triads or of the charge-rotation at u=0. Compact auxiliary parameters below
are used *only* to bound the rational coefficient, never as physical slots
in the flux identity. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry SpinEnd
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

private def coefficientSlot (p n a j:ℝ) (np:0<n) (lapse:n≤p+1-(a^2+j^2)/2)
    (valid:0≤1+n^2-p^2-(a^2+j^2)) : ActualPairSlot where
  a:=a
  j:=j
  p:=p
  n:=n
  m:=p+1-(a^2+j^2)/2
  W₀:=1+n^2-p^2-(a^2+j^2)
  K₂:=0
  E₁:=0
  B₁:=0
  magnetic:=0
  c:=0
  lapse_nonneg:=np.le
  lapse_compare:=lapse
  m_pos:=np.trans_le lapse
  W_nonneg:=valid
  K_nonneg:=le_rfl
  m_exact:=rfl
  W_exact:=rfl
  B_exact:=by simp [qRaw]

/-- Changes of normalized frame or first potential phase cannot spoil the
compact constant: even arbitrary discontinuous a,j with the actual
constraints are covered by one compact parameter box over the original J. -/
theorem compact_weight_from_lapse_and_potential
    {Q:Type*} [TopologicalSpace Q] (S:Q→ActualPairSlot)
    (pc:Continuous (fun q=>(S q).p)) (nc:Continuous (fun q=>(S q).n))
    (J:Set Q) (compact:IsCompact J) (interior:∀q∈J,0<(S q).n) :
    ∃L:ℝ,0<L ∧ ∀q∈J,195*commonDefectWeight (S q)≤L := by
  classical
  let B:=Set.Icc (-2:ℝ) 2
  let _ : CompactSpace J:=isCompact_iff_compactSpace.mp compact
  let _ : CompactSpace B:=isCompact_iff_compactSpace.mp isCompact_Icc
  let T:=J×(B×B)
  let p:T→ℝ:=fun x=>(S x.1.val).p
  let n:T→ℝ:=fun x=>(S x.1.val).n
  let a:T→ℝ:=fun x=>x.2.1.val
  let j:T→ℝ:=fun x=>x.2.2.val
  have cp:Continuous p:=pc.comp (continuous_subtype_val.comp continuous_fst)
  have cn:Continuous n:=nc.comp (continuous_subtype_val.comp continuous_fst)
  have ca:Continuous a:=continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have cj:Continuous j:=continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  let U:Set T:={x | n x≤p x+1-(a x^2+j x^2)/2 ∧ 0≤1+n x^2-p x^2-(a x^2+j x^2)}
  have cl:IsClosed U:=
    (isClosed_le cn ((cp.add_const 1).sub (((ca.pow 2).add (cj.pow 2)).div_const 2))).inter
      (isClosed_le continuous_const (((continuous_const.add (cn.pow 2)).sub (cp.pow 2)).sub ((ca.pow 2).add (cj.pow 2))))
  let _ : CompactSpace U:=isCompact_iff_compactSpace.mp cl.isCompact
  let s:U→ActualPairSlot:=fun x=>coefficientSlot (p x.val) (n x.val) (a x.val) (j x.val)
    (interior x.val.1.val x.val.1.property) x.property.1 x.property.2
  have continuousC:Continuous (fun x:U=>commonDefectWeight (s x)):=
    actual_paired_common_coercive_weight_physical_continuity s (ca.comp continuous_subtype_val)
      (cj.comp continuous_subtype_val) (cp.comp continuous_subtype_val) (cn.comp continuous_subtype_val)
  have BC:=isCompact_range (continuousC.const_mul (195:ℝ))
  obtain ⟨A,upper⟩:=BC.bddAbove
  refine ⟨max A 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro q hq
  have half:=(S q).half_charge_small.2
  change ((S q).a^2+(S q).j^2)/2<1 at half
  have aSq : (S q).a^2≤(2:ℝ)^2 := by nlinarith only [half,sq_nonneg (S q).j]
  have jSq : (S q).j^2≤(2:ℝ)^2 := by nlinarith only [half,sq_nonneg (S q).a]
  have bound (z:ℝ) (b:z^2≤(2:ℝ)^2) : z∈B := by
    have h:|z|≤2:=(sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤2)).mp (by rwa [sq_abs])
    exact abs_le.mp h
  let x:T:=(⟨q,hq⟩,(⟨(S q).a,bound _ aSq⟩,⟨(S q).j,bound _ jSq⟩))
  have valid:x∈U := by
    exact ⟨(S q).lapse_compare.trans_eq (S q).m_exact,(S q).W_nonneg.trans_eq (S q).W_exact⟩
  let y:U:=⟨x,valid⟩
  have same:commonDefectWeight (S q)=commonDefectWeight (s y):=rfl
  rw [same]
  exact (upper ⟨y,rfl⟩).trans (le_max_left _ _)

theorem scalar_lower_on_every_actual_compact
    {Q:Type*} [TopologicalSpace Q] {C:ActualSpatialMetricAtlas Q}
    {t R:Q→ℝ} {E Z:RestActualSpatialDivergenceField C}
    (G:ActualUnreflectedPhysicalPairedGeometry t R E Z) (K:Q→M3)
    (point:OriginalScalarComparison G K)
    (pc:Continuous (fun q=>(G.S q).p)) (nc:Continuous (fun q=>(G.S q).n))
    (J:Set Q) (compact:IsCompact J) (interior:∀q∈J,0<(G.S q).n) :
    ∃c:ℝ,0<c ∧ ∀(v w:Q→ℝ)(q:Q),q∈J → 0<(v q)^2+(w q)^2 →
      c*((v q)^2+(w q)^2)*defectQuadratic (G.S q)≤scalarBulk G v w q := by
  obtain ⟨L,Lp,upper⟩:=compact_weight_from_lapse_and_potential G.S pc nc J compact interior
  refine ⟨L⁻¹,inv_pos.mpr Lp,?_⟩
  intro v w q hq W
  have P:=(point v w q W).2.2.2.1
  have r:0≤scalarBulk G v w q:=(point v w q W).2.1
  have paid:((v q)^2+(w q)^2)*defectQuadratic (G.S q)≤L*scalarBulk G v w q:=
    P.trans (mul_le_mul_of_nonneg_right (upper q hq) r)
  have reduced:(((v q)^2+(w q)^2)*defectQuadratic (G.S q))/L≤scalarBulk G v w q:=
    (div_le_iff₀ Lp).mpr (paid.trans_eq (mul_comm _ _))
  calc
    _=(((v q)^2+(w q)^2)*defectQuadratic (G.S q))/L:=by ring
    _≤_:=reduced

#print axioms compact_weight_from_lapse_and_potential
#print axioms scalar_lower_on_every_actual_compact
end
end EMClassification.Tod3.C30RSeatFlux
