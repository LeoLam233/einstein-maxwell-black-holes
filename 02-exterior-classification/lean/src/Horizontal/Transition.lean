import C30RSeatHorizontalGauge
import C30RSeatHorizontalStationary
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Re-expression on an actual overlap of two stationary charts of the
original physical DOC. The change of coordinates is obtained from the
genuine invertible chart jet, not supplied as overlap data. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter Function StationaryRicci StationaryTransform StationaryPrimitive Tod4
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section

theorem c30rChartJetBijection (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (d : DifferentiableAt ℝ f x) (u : IsUnit (actualChartJacobian f x).det) :
    Function.Bijective (fderiv ℝ f x) := by
  let J := actualChartJacobian f x
  have h (v : SpaceTimeModel) (a : Ix4) : (fderiv ℝ f x v) a=(J *ᵥ (fun i=>v i)) a := by
    calc
      _ = (fderiv ℝ f x (∑ i,v i • eAxis i)) a := congrArg (fun z : SpaceTimeModel=>(fderiv ℝ f x z) a) (sum_smul_eAxis v).symm
      _ = _ := by
        simp only [map_sum,map_smul,Matrix.mulVec,dotProduct]
        change (∑ i,v i • (fderiv ℝ f x) (eAxis i)) a=_
        rw [show (∑ i,v i • (fderiv ℝ f x) (eAxis i)) a=∑ i, v i*(fderiv ℝ f x (eAxis i)) a by
          change axisRead a (∑ i,v i • (fderiv ℝ f x) (eAxis i))=_
          simp only [map_sum,map_smul,smul_eq_mul]; rfl]
        exact Finset.sum_congr rfl (fun i _=>by rw [show J a i=(fderiv ℝ f x (eAxis i)) a from actual_axis_jacobian f x d a i]; ring)
  have inj : Injective (fderiv ℝ f x) := by
    intro v z vz
    have he : J *ᵥ (fun i=>v i)=J *ᵥ (fun i=>z i) := funext (fun a=>(h v a).symm.trans ((congrArg (fun t : SpaceTimeModel=>t a) vz).trans (h z a)))
    have e := congrArg (fun q : Ix4→ℝ=>J⁻¹ *ᵥ q) he
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul J u,Matrix.one_mulVec,Matrix.one_mulVec] at e
    exact by ext a; exact congrFun e a
  exact ⟨inj,(LinearMap.injective_iff_surjective (f := (fderiv ℝ f x).toLinearMap)).mp inj⟩

private theorem c30rTrueChartJetEquiv (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (d : DifferentiableAt ℝ f x) (u : IsUnit (actualChartJacobian f x).det) :
    ∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,HasFDerivAt f L.toContinuousLinearMap x := by
  let A := fderiv ℝ f x
  let L := (LinearEquiv.ofBijective A.toLinearMap (c30rChartJetBijection f x d u)).toContinuousLinearEquiv
  refine ⟨L,?_⟩
  change HasFDerivAt f A x
  exact d.hasFDerivAt

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p q : H.outside}

def c30rAmbientWrite (W : ActualAffinePhysicalBox H p) (m : M) (x : SpaceTimeModel) :=
  extChartAt STModel m (W.read x).val

theorem c30rAmbientWrite_smooth (W : ActualAffinePhysicalBox H p) (m : M)
    (x : SpaceTimeModel) (hx : x∈W.dom) (good : (W.read x).val∈(extChartAt STModel m).source) :
    ContDiffAt ℝ ∞ (c30rAmbientWrite W m) x := by
  have A : ContMDiffOn STModel STModel ∞ (fun z=>(W.read z).val) W.dom :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn W.smooth
  have c : ContMDiffAt STModel 𝓘(ℝ,SpaceTimeModel) ∞ (extChartAt STModel m) (W.read x).val :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using good)
  exact contMDiffAt_iff_contDiffAt.mp (c.comp x (A.contMDiffAt (W.dom_open.mem_nhds hx)))

set_option maxHeartbeats 4000000 in
/-- The original flow itself gives the stationary generator of the true
overlap. Pointwise matching of elapsed clocks, as opposed to their
differentials, is not assumed. -/
theorem c30rNativeBoxOverlap (W : ActualAffinePhysicalBox H p) (V : ActualAffinePhysicalBox H q)
    (u v : SpaceTimeModel) (hu : u∈W.dom) (hv : v∈V.dom) (meet : W.read u=V.read v) :
    ∃ (U : Set SpaceTimeModel) (f : SpaceTimeModel→SpaceTimeModel),
      IsOpen U ∧ u∈U ∧ U⊆W.dom ∧ MapsTo f U V.dom ∧ f u=v ∧
      ContDiffOn ℝ ∞ f U ∧ (∀ z∈U,V.read (f z)=W.read z) ∧
      ∀ z∈U,fderiv ℝ f z (eAxis 0)=eAxis 0 := by
  let E := extChartAt STModel q.val
  let A := c30rAmbientWrite W q.val
  let g := V.coordinates
  have vp : ContDiffAt ℝ ∞ g v := (V.coordinates_smooth v hv).contDiffAt (V.dom_open.mem_nhds hv)
  obtain ⟨L,LD⟩ := c30rTrueChartJetEquiv g v (vp.differentiableAt (by simp)) (V.unit v hv)
  let K := vp.toOpenPartialHomeomorph g LD (by simp)
  have sv : v∈K.source := vp.mem_toOpenPartialHomeomorph_source LD (by simp)
  have eq : A u=g v := congrArg (fun z : H.actualOutsideOpen=>E z.val) meet
  let f : SpaceTimeModel→SpaceTimeModel := K.symm ∘ A
  have fv : f u=v := by change K.symm (A u)=v; rw [eq]; exact K.left_inv sv
  have R : ContMDiffOn STModel STModel ∞ (fun z=>(W.read z).val) W.dom :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn W.smooth
  let V₀ := W.dom ∩ (fun z=>(W.read z).val) ⁻¹' E.source
  have V₀o : IsOpen V₀ := R.continuousOn.isOpen_inter_preimage W.dom_open (isOpen_extChartAt_source _)
  have u0 : u∈V₀ := ⟨hu,by change (W.read u).val∈E.source; rw [meet]; exact V.physical v hv⟩
  have AS (z : SpaceTimeModel) (hz : z∈V₀) : ContDiffAt ℝ ∞ A z := c30rAmbientWrite_smooth W q.val z hz.1 hz.2
  let I := V₀ ∩ A ⁻¹' K.target
  have Io : IsOpen I := ContinuousOn.isOpen_inter_preimage (f:=A) (fun z hz=>(AS z hz).continuousAt.continuousWithinAt) V₀o K.open_target
  have ui : u∈I := ⟨u0,by change A u∈K.target; rw [eq]; exact K.map_source sv⟩
  have FC (z : SpaceTimeModel) (hz : z∈I) : ContinuousAt f z :=
    (K.symm.continuousOn.continuousAt (K.open_target.mem_nhds hz.2)).comp ((AS z hz.1).continuousAt)
  let U := I ∩ f ⁻¹' V.dom
  have op : IsOpen U := ContinuousOn.isOpen_inter_preimage (f:=f) (fun z hz=>(FC z hz).continuousWithinAt) Io V.dom_open
  have uu : u∈U := ⟨ui,by change f u∈V.dom; rw [fv]; exact hv⟩
  have ks (z : SpaceTimeModel) (hz : z∈U) : f z∈K.source := K.map_target hz.1.2
  have phys (z : SpaceTimeModel) (hz : z∈U) : V.read (f z)=W.read z := by
    apply Subtype.ext
    apply E.injOn (V.physical (f z) hz.2) hz.1.1.2
    exact K.right_inv hz.1.2
  have fs (z : SpaceTimeModel) (hz : z∈U) : ContDiffAt ℝ ∞ f z := by
    have cg : ContDiffAt ℝ ∞ g (f z) := (V.coordinates_smooth (f z) hz.2).contDiffAt (V.dom_open.mem_nhds hz.2)
    obtain ⟨L',d'⟩ := c30rTrueChartJetEquiv g (f z) (cg.differentiableAt (by simp)) (V.unit (f z) hz.2)
    let K' := cg.toOpenPartialHomeomorph g d' (by simp)
    have l : f z∈K'.source := cg.mem_toOpenPartialHomeomorph_source d' (by simp)
    have close := (FC z hz.1).eventually (K'.open_source.mem_nhds l)
    have germ : f =ᶠ[𝓝 z] K'.symm ∘ A := by
      filter_upwards [close,op.mem_nhds hz] with y hy yy
      have agree : K' (f y)=A y := K.right_inv yy.1.2
      exact (K'.left_inv hy).symm.trans (congrArg K'.symm agree)
    have ci : ContDiffAt ℝ ∞ K'.symm (g (f z)) := cg.to_localInverse d' (by simp)
    have eql : g (f z)=A z := K.right_inv hz.1.2
    rw [eql] at ci
    exact (ci.comp z (AS z hz.1.1)).congr_of_eventuallyEq germ
  refine ⟨U,f,op,uu,fun z hz=>hz.1.1.1,fun z hz=>hz.2,fv,fun z hz=>(fs z hz).contDiffWithinAt,phys,?_⟩
  intro z hz
  let α := fun r : ℝ=>z+r • eAxis 0
  let β := fun r : ℝ=>f z+r • eAxis 0
  have da : HasDerivAt α (eAxis 0) 0 := by
    simpa [α] using (((hasDerivAt_id (0:ℝ)).smul_const (eAxis 0)).const_add z)
  have db : HasDerivAt β (eAxis 0) 0 := by
    simpa [β] using (((hasDerivAt_id (0:ℝ)).smul_const (eAxis 0)).const_add (f z))
  have α0 : α 0=z := by simp [α]
  have β0 : β 0=f z := by simp [β]
  have loc : ∀ᶠ r in 𝓝 (0:ℝ),α r∈U := da.continuousAt (by rw [α0]; exact op.mem_nhds hz)
  have bloc : ∀ᶠ r in 𝓝 (0:ℝ),β r∈K.source := db.continuousAt (by rw [β0]; exact K.open_source.mem_nhds (ks z hz))
  have line : f ∘ α=ᶠ[𝓝 (0:ℝ)]β := by
    filter_upwards [loc,bloc] with r hr hb
    apply K.injOn (ks _ hr) hb
    change E (V.read (f (α r))).val=E (V.read (β r)).val
    rw [phys _ hr]
    change E (W.read (z+r • eAxis 0)).val=E (V.read (f z+r • eAxis 0)).val
    rw [W.shift,V.shift,phys z hz]
  have df := (fs z hz).differentiableAt (by simp : (∞:ℕ∞ω)≠0)
  have dfa : HasFDerivAt f (fderiv ℝ f z) (α 0) := α0.symm ▸ df.hasFDerivAt
  exact (dfa.comp_hasDerivAt 0 da).unique (db.congr_of_eventuallyEq line)

theorem c30rTripleShiftConstant (U : Set SpaceTimeModel) (Ou : IsOpen U) (Cu : IsPreconnected U)
    (a b c : SpaceTimeModel→V4) (p q r : SpaceTimeModel→ℝ)
    (x₀ : SpaceTimeModel) (xU : x₀∈U)
    (P : ∀ x∈U,HasFDerivAt p (c30rGaugeOne (b x-a x)) x)
    (Q : ∀ x∈U,HasFDerivAt q (c30rGaugeOne (c x-b x)) x)
    (R : ∀ x∈U,HasFDerivAt r (c30rGaugeOne (a x-c x)) x) :
    ∀ x∈U,p x+q x+r x=p x₀+q x₀+r x₀ := by
  let z : SpaceTimeModel→ℝ := p+q+r
  have dz (x : SpaceTimeModel) (hx : x∈U) : HasFDerivAt z (0 : SpaceTimeModel→L[ℝ] ℝ) x := by
    have tel : c30rGaugeOne (b x-a x)+c30rGaugeOne (c x-b x)+c30rGaugeOne (a x-c x)=0 := by
      ext v
      conv_lhs => rw [←sum_smul_eAxis v]
      simp only [map_sum,map_smul,add_apply,c30rGaugeOne_axis,Pi.sub_apply,zero_apply,smul_eq_mul]
      simp
    rw [←tel]
    exact ((P x hx).add (Q x hx)).add (R x hx)
  intro x hx
  exact Ou.is_const_of_fderiv_eq_zero Cu (fun z hz=>(dz z hz).differentiableAt.differentiableWithinAt)
    (fun z hz=>(dz z hz).fderiv) hx xU

#print axioms c30rNativeBoxOverlap
#print axioms c30rTripleShiftConstant
end
end EMClassification.Tod3.ChartCovariance
