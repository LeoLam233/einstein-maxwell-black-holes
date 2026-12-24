import C30RSeatSpin.OriginalPhysicalTheSameWholeTimelikeMaterialWindowIdentifiesItsAlreadyChosenFinalRoofByStationarity
import C30RTod6EachSignedPositiveMaterialChartOfTheFinalSectionReadsEveryBoundedPhysicalTimeAtAllPointsOfOneUnscaledAngularNeighborhood
import Mathlib.Topology.Maps.Proper.Basic

/-! The existing signed roof itself is the unique bounded material
crossing on one complete punctured product of original angular labels.
The physical readout applies at the actual radius r with no epsilon-sized
shrink of the angular neighborhood. Bounded uniqueness also supplies
joint continuity in the original label, without rechoosing a roof. -/
namespace EMClassification.Tod4
open Set Filter Function Metric Topology TopologicalSpace
open Tod3.RestHarmonic Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open EMClassification.C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem trueUniqueBoundedContinuousRootOnItsOwnLabelSet
    {Z:Type*}[TopologicalSpace Z](T:Set ℝ)(tc:IsCompact T)(f:Z→ℝ→ℝ)(v:Z→ℝ)
    (real:∀z,v z∈T)(test:∀z t,t∈T→(t=f z t↔t=v z))
    (continuousEval:Continuous (fun p:Z×↥T=>f p.1 p.2.val)):Continuous v:=by
  letI:CompactSpace ↥T:=isCompact_iff_compactSpace.mp tc
  let g:Z→↥T:=fun z=>⟨v z,real z⟩
  have eq:g.graph={p:Z×↥T|p.2.val=f p.1 p.2.val}:=by
    ext p
    change g p.1=p.2 ↔ p.2.val=f p.1 p.2.val
    rw [test p.1 p.2.val p.2.property]
    exact ⟨fun e=>(congrArg Subtype.val e).symm,fun t=>Subtype.ext t.symm⟩
  have closed:IsClosed g.graph:=by
    rw [eq]
    exact isClosed_eq (continuous_subtype_val.comp continuous_snd) continuousEval
  exact continuous_subtype_val.comp (continuous_of_isClosed_graph closed)

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
variable {M S Y:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace Y]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

theorem c30rTod2_the_actual_already_selected_signed_positive_roof_is_the_unique_bounded_material_intersection_on_an_entire_true_open_angular_foot
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:OpenPartialHomeomorph Q (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(act:StationaryFlow Y)
    (ac:Continuous (fun p:ℝ×Y=>act.eval p.1 p.2))
    (X:E→M)(g:ℝ→Cov2)(g₁:Cov2)(W:Opens E)(κ μ ν sign lo B:ℝ)(y:Y)(yk:y∈k.source)
    (bp:0≤B)(sigma:sign^2=1)(targets:∀a>lo,∀u:Y,(a,u)∈e.target)
    (original:C30RTod6SamePhysicalPositiveSectorForAnOriginalUncutEnd Qe N e k act X g g₁ W κ μ ν sign lo (k y))
    (w:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1)
    (O₀:Opens Ω)(yO:k y∈O₀)(d₀:ℝ)(dp:0<d₀)(v:ℝ×Ω→ℝ)
    (meas:∀p∈Ioo (0:ℝ) d₀×ˢ(O₀:Set Ω), |v p|≤B ∧
      sign*v p=w (e.symm (-Real.log p.1,act.eval (-v p) (k.symm p.2))) ∧
      0<deriv (fun r:ℝ=>r*Real.cosh (κ*v (r,p.2))) p.1):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ContMDiff CutModel RModel ∞ w →
    (∀p,c30rZeroPhysicalGraphLaw N Qe p (c30rNativeHeight H w p)) →
    ∃O:Set Y,IsOpen O ∧ y∈O ∧ O⊆k.source ∧ ∃d>0,d≤d₀ ∧ d≤Real.exp (-lo) ∧
      let A:=Ioo (0:ℝ) d×ˢO
      let h:=fun p:ℝ×Y=>v (p.1,k p.2)
      ContinuousOn h A ∧ ∀p∈A,h p∈Icc (-B) B ∧
        (∀t∈Icc (-B) B,t=sign*w (e.symm (-Real.log p.1,act.eval (-t) p.2))↔t=h p) ∧
        (∃D>0,HasDerivAt (fun r:ℝ=>r*Real.cosh (κ*h (r,p.2))) D p.1):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro ws law
  obtain ⟨S,yS,δ,δp,pay⟩:=
    c30rTod6_the_same_registered_positive_sector_supplies_all_bounded_material_time_lines_on_a_single_unscaled_open_angular_foot_of_its_original_writer
      N Qe e k act X g g₁ W κ μ ν sign lo B (k y) bp original
  let O:=k.source∩k ⁻¹' ((O₀:Set Ω)∩S)
  have Oo:IsOpen O:=k.continuousOn.isOpen_inter_preimage k.open_source (O₀.isOpen.inter S.isOpen)
  have yO':y∈O:=⟨yk,yO,yS⟩
  let d:=min d₀ (min δ (Real.exp (-lo)))
  have dr:0<d:=lt_min dp (lt_min δp (Real.exp_pos _))
  have d₁:d≤d₀:=min_le_left _ _
  have d₂:d≤δ:=(min_le_right _ _).trans (min_le_left _ _)
  have d₃:d≤Real.exp (-lo):=(min_le_right _ _).trans (min_le_right _ _)
  let A:=Ioo (0:ℝ) d×ˢO
  let h:=fun p:ℝ×Y=>v (p.1,k p.2)
  let I:=Icc (-B) B
  let Qp:=fun p:ℝ×Y=>fun t:ℝ=>e.symm (-Real.log p.1,act.eval (-t) p.2)
  let pair:=fun p:(ℝ×Y)×ℝ=>(-Real.log p.1.1,act.eval (-p.2) p.1.2)
  have sq:sign*sign=1:=by simpa only [pow_two] using sigma
  have readable(p:ℝ×Y)(hp:p∈A)(t:ℝ):pair (p,t)∈e.target:=by
    apply targets
    have r:=Real.exp_lt_exp.mp (show Real.exp (Real.log p.1)<Real.exp (-lo) by
      rw [Real.exp_log hp.1.1]; exact hp.1.2.trans_le d₃)
    change lo< -Real.log p.1
    linarith only [r]
  have localFoot(p:ℝ×Y)(hp:p∈A):(p.1,k p.2)∈Ioo (0:ℝ) d₀×ˢ(O₀:Set Ω):=
    ⟨⟨hp.1.1,hp.1.2.trans_le d₁⟩,hp.2.2.1⟩
  have hI(p:ℝ×Y)(hp:p∈A):h p∈I:=abs_le.mp (meas (p.1,k p.2) (localFoot p hp)).1
  have root(p:ℝ×Y)(hp:p∈A)(t:ℝ)(ht:t∈I):t=sign*w (Qp p t)↔t=h p:=by
    obtain ⟨U,ev,price⟩:=pay (k p.2) hp.2.2.2 p.1 ⟨hp.1.1,hp.1.2.trans_le d₂⟩
    let z(s:ℝ):E:=actualAxisRepack.symm (s,endUnitAxis 0)
    let v₀:=fun z:E=>e.symm (-Real.log (c30rTod5FiniteZoomMaterialRadius p.1 z),
      act.eval (-(axisRead 0 z)) (k.symm (c30rTod5FiniteZoomMaterialAngle (k p.2) p.1 z)))
    have read(t:ℝ):v₀ (z t)=Qp p t:=by
      have r:=c30rLead14_actualAxisRepack_symm_reads_all_slots (t,endUnitAxis 0)
      have a₀:axisRead 0 (z t)=t:=r.1
      have a₁:axisRead 1 (z t)=1:=by simpa [z,endUnitAxis,axisRead] using r.2 0
      have a₂:axisRead 2 (z t)=0:=by simpa [z,endUnitAxis,axisRead] using r.2 1
      have a₃:axisRead 3 (z t)=0:=by simpa [z,endUnitAxis,axisRead] using r.2 2
      dsimp only [v₀,Qp,c30rTod5FiniteZoomMaterialRadius,c30rTod5FiniteZoomMaterialAngle]
      rw [a₀,a₁,a₂,a₃,mul_one]
      change e.symm (-Real.log p.1,act.eval (-t) (k.symm (k p.2+p.1 • (0:Ω))))=_
      rw [smul_zero,add_zero,k.left_inv hp.2.1]
    have tc:Continuous (fun t:ℝ=>pair (p,t)):=by
      change Continuous (fun t:ℝ=>(-Real.log p.1,act.eval (-t) p.2))
      have C:Continuous (fun t:ℝ=>(-t,p.2)):=continuous_id.neg.prodMk continuous_const
      exact (continuous_const:Continuous (fun _:ℝ=>-Real.log p.1)).prodMk (ac.comp C)
    have qc:ContinuousOn (Qp p) I:=
      e.continuousOn_symm.comp tc.continuousOn (fun t _=>readable p hp t)
    have use:ContinuousOn (v₀∘z) I:=qc.congr (fun t _=>read t)
    have own:sign*h p=w (Qp p (h p)):=by
      have c:=(meas (p.1,k p.2) (localFoot p hp)).2.1
      change sign*h p=w (e.symm (-Real.log p.1,act.eval (-h p) (k.symm (k p.2)))) at c
      rwa [k.left_inv hp.2.1] at c
    have eqh:sign*h p=w (v₀ (z (h p))):=by rw [read];exact own
    have iff:=c30rTod2_the_same_measured_timelike_positive_fibre_identifies_its_genuine_uncut_roof_on_the_whole_bounded_interval_without_a_second_filling_choice
      N Qe w gap X μ ν κ p.1 sign (k p.2) (endUnitAxis 0) v₀ U B (h p) ev price use (hI p hp) eqh ws law t ht
    have sh:(sign*t=w (Qp p t))↔t=h p:=by
      change (sign*t=w (v₀ (z t)))↔t=h p at iff
      rwa [read t] at iff
    refine Iff.trans ?_ sh
    constructor
    · intro eq
      calc sign*t=sign*(sign*w (Qp p t)):=congrArg (fun a:ℝ=>sign*a) eq
           _=w (Qp p t):=by rw [←mul_assoc,sq,one_mul]
    · intro eq
      have e:=congrArg (fun a:ℝ=>sign*a) eq
      rwa [←mul_assoc,sq,one_mul] at e
  have Hc:ContinuousOn h A:=by
    let Z:=↥A
    let ctx:=fun p:Z×↥I=>pair (p.1.val,p.2.val)
    have radius:Continuous (fun p:Z×↥I=>p.1.val.1):=continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have ang:Continuous (fun p:Z×↥I=>p.1.val.2):=continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
    have clock:Continuous (fun p:Z×↥I=>p.2.val):=continuous_subtype_val.comp continuous_snd
    have lg:Continuous (fun p:Z×↥I=>Real.log p.1.val.1):=
      continuous_iff_continuousAt.mpr (fun p=>by
        have rAt:ContinuousAt (fun q:Z×↥I=>q.1.val.1) p:=radius.continuousAt
        have lAt:ContinuousAt Real.log (p.1.val.1):=Real.continuousAt_log p.1.property.1.1.ne'
        change Tendsto Real.log (𝓝 (p.1.val.1)) (𝓝 (Real.log (p.1.val.1))) at lAt
        change Tendsto (fun z:Z×↥I=>z.1.val.1) (𝓝 p) (𝓝 (p.1.val.1)) at rAt
        change Tendsto (Real.log ∘ (fun z:Z×↥I=>z.1.val.1)) (𝓝 p) (𝓝 (Real.log (p.1.val.1)))
        exact lAt.comp rAt)
    have ctxc:Continuous ctx:=lg.neg.prodMk (ac.comp (clock.neg.prodMk ang))
    have go:Continuous (e.symm∘ctx):=
      continuousOn_univ.mp (e.continuousOn_symm.comp ctxc.continuousOn
        (fun p _=>readable p.1.val p.1.property p.2.val))
    have exactEval:Continuous (fun p:Z×↥I=>sign*w (Qp p.1.val p.2.val)):=
      continuous_const.mul (ws.continuous.comp go)
    exact continuousOn_iff_continuous_restrict.mpr
      (trueUniqueBoundedContinuousRootOnItsOwnLabelSet (Z:=Z) I isCompact_Icc
        (fun z t=>sign*w (Qp z.val t)) (fun z=>h z.val)
        (fun z=>hI z.val z.property) (fun z t ht=>root z.val z.property t ht) exactEval)
  refine ⟨O,Oo,yO',inter_subset_left,d,dr,d₁,d₃,Hc,?_⟩
  intro p hp
  refine ⟨hI p hp,fun t ht=>root p hp t ht,?_⟩
  let row:=fun r:ℝ=>r*Real.cosh (κ*h (r,p.2))
  have rp:0<deriv row p.1:=(meas (p.1,k p.2) (localFoot p hp)).2.2
  have df:DifferentiableAt ℝ row p.1:=differentiableAt_of_deriv_ne_zero rp.ne'
  exact ⟨deriv row p.1,rp,df.hasDerivAt⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_actual_already_selected_signed_positive_roof_is_the_unique_bounded_material_intersection_on_an_entire_true_open_angular_foot
