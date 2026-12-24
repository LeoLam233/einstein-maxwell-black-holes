import C30RTod5TheRealProductAngularRoomSuppliesItsOwnActualEuclideanKillingAreaChartWithTheSameFourMetricSlotsR4
import C30RTod5OneActualAngularMetricMakesItsNativeGramTransitionsExactlyCongruentAcrossTheSameSectorChartsR3
import C30RSeatEndsTheGenuineMixedAngularIsometryAtlasRecognizesTheSameMaterialCutAndTheSameRegisteredOriginAcrossIndependentPhaseChoicesInItsOwnCoordinates

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology TopologicalSpace
open EMClassification ClassificationInput Tod4 Tod3.Recovery
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "A₂" => RealAnglePlane
local notation "IA" => 𝓘(ℝ,RealAnglePlane)
local notation "IT" => 𝓘(ℝ,ℝ)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- Write the original physical action in one of its own measured angle
charts. The actual derivative of the inverse chart transports each
tangent leg in the same chart, including near stationary fixed points. -/
theorem c30rTod5_one_actual_native_written_angular_flow_pays_its_convex_area_primitive
    {N : Type*} [TopologicalSpace N] [ChartedSpace A₂ N] [IsManifold IA ∞ N]
    (P : ℝ→N→N) (P₀ : ∀ x,P 0 x=x)
    (flow : ContMDiff (RModel.prod IA) IA ∞ (fun z : ℝ×N=>P z.1 z.2))
    (ind : ∀ t,ContMDiff IA IA ∞ (P t))
    (γ : N→A₂→L[ℝ]A₂→L[ℝ]ℝ) (g : A₂→A₂→L[ℝ]A₂→L[ℝ]ℝ)
    (geo : ∀ t x,∀ v w : TangentSpace IA x,
      γ (P t x) (mfderiv IA IA (P t) x v) (mfderiv IA IA (P t) x w)=γ x v w)
    (i : N) :
    let e := chartAt A₂ i
    let φ := fun z : ℝ×A₂=>e (P z.1 (e.symm z.2))
    (∀ z∈e.target,∀ v w : A₂,
      γ (e.symm z) (mfderiv IA IA e.symm z v) (mfderiv IA IA e.symm z w)=g z v w) →
    (∀ x v w,γ x v w=γ x w v) →
    (∀ x v,v≠0→0<γ x v v) →
    (∀ z∈e.target,∀ v w : A₂,ContDiffAt ℝ ∞ (fun a=>g a v w) z) →
    ∀ (V : Set A₂),IsOpen V→Convex ℝ V→V⊆e.target→
    let S := c30rTod5ReadSameProductAngle ⁻¹' V
    ∃ R : KNActualHorizonAngularKillingRoom S,
      (∀ z∈S,
        R.E z=g (c30rTod5ReadSameProductAngle z) (1,0) (1,0) ∧
        R.F z=g (c30rTod5ReadSameProductAngle z) (1,0) (0,1) ∧
        R.G z=g (c30rTod5ReadSameProductAngle z) (0,1) (0,1) ∧
        (R.u z,R.v z)=c30rTod5PhysicalChartAngularVelocity φ (c30rTod5ReadSameProductAngle z)) ∧
      ∃ L : E₂→ℝ,∀ z∈S,HasFDerivAt L (knActualHorizonRoomAreaCovector R z) z := by
  intro e φ back sym pos sm V Vo Vc Vt S
  have es (x : N) (X : x∈e.source) : ContMDiffAt IA IA ∞ (e : N→A₂) x :=
    (contMDiffOn_chart (I:=IA) (x:=i)).contMDiffAt (e.open_source.mem_nhds X)
  have eb (z : A₂) (Z : z∈e.target) : ContMDiffAt IA IA ∞ (e.symm : A₂→N) z :=
    (contMDiffOn_chart_symm (I:=IA) (x:=i)).contMDiffAt (e.open_target.mem_nhds Z)
  have chartInv (z : A₂) (Z : z∈e.target) (v : A₂) :
      mfderiv IA IA (e : N→A₂) (e.symm z) (mfderiv IA IA (e.symm : A₂→N) z v)=v := by
    have eq : (e : N→A₂) ∘ (e.symm : A₂→N)=ᶠ[𝓝 z] id :=
      (e.open_target.eventually_mem Z).mono (fun y h=>e.right_inv h)
    have Q := eq.mfderiv_eq (I:=IA) (I':=IA)
    rw [mfderiv_id] at Q
    have h := mfderiv_comp_apply (I:=IA) (I':=IA) (I'':=IA)
      (f:=(e.symm : A₂→N)) (g:=(e : N→A₂)) z
      ((es _ (e.map_target Z)).mdifferentiableAt (by simp))
      ((eb z Z).mdifferentiableAt (by simp)) v
    exact h.symm.trans (DFunLike.congr_fun Q v)
  have incoming (z : A₂) (Z : z∈e.target) :
      ∀ᶠ s : ℝ in 𝓝 0,P s (e.symm z)∈e.source := by
    have hs : ContinuousAt (fun s : ℝ=>P s (e.symm z)) 0 :=
      flow.continuous.continuousAt.comp (continuous_id.prodMk continuous_const).continuousAt
    apply hs.preimage_mem_nhds
    rw [P₀]
    exact e.open_source.mem_nhds (e.map_target Z)
  have jointSmooth (s : ℝ) (z : A₂) (Z : z∈e.target) (Y : P s (e.symm z)∈e.source) :
      ContDiffAt ℝ ∞ φ (s,z) := by
    let J := 𝓘(ℝ,ℝ×A₂)
    let pair : ℝ×A₂→ℝ×N := fun v=>(v.1,e.symm v.2)
    have fstS : ContMDiffAt J IT ∞ (fun v : ℝ×A₂=>v.1) (s,z) :=
      contMDiffAt_iff_contDiffAt.mpr (ContinuousLinearMap.fst ℝ ℝ A₂).contDiff.contDiffAt
    have sndS : ContMDiffAt J IA ∞ (fun v : ℝ×A₂=>v.2) (s,z) :=
      contMDiffAt_iff_contDiffAt.mpr (ContinuousLinearMap.snd ℝ ℝ A₂).contDiff.contDiffAt
    have a : ContMDiffAt J (RModel.prod IA) ∞ pair (s,z) := fstS.prodMk ((eb z Z).comp (s,z) sndS)
    have b : ContMDiffAt J IA ∞ (fun q : ℝ×A₂=>P q.1 (e.symm q.2)) (s,z) :=
      flow.contMDiffAt.comp (s,z) a
    exact contMDiffAt_iff_contDiffAt.mp ((es _ Y).comp (s,z) b)
  have phys (z : A₂) (Z : z∈e.target) (v w : A₂) : ∀ᶠ s : ℝ in 𝓝 0,
      g (φ (s,z)) (fderiv ℝ φ (s,z) (0,v)) (fderiv ℝ φ (s,z) (0,w))=g z v w := by
    filter_upwards [incoming z Z] with t T
    let x := e.symm z
    let τ : A₂→A₂ := fun y=>φ (t,y)
    let κ : A₂→N := (P t)∘(e.symm : A₂→N)
    have cκ : ContMDiffAt IA IA ∞ κ z := (ind t).contMDiffAt.comp z (eb z Z)
    have cτ : ContMDiffAt IA IA ∞ τ z := (es _ T).comp z cκ
    have τT : τ z∈e.target := e.map_source T
    have τx : e.symm (τ z)=P t x := e.left_inv T
    have pre : ∀ᶠ y in 𝓝 z,κ y∈e.source :=
      cκ.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds T)
    have eq : ((e.symm : A₂→N)∘τ)=ᶠ[𝓝 z]κ := pre.mono (fun y h=>e.left_inv h)
    have col (u : A₂) :
        mfderiv IA IA (e.symm : A₂→N) (τ z) (fderiv ℝ τ z u)=
          mfderiv IA IA (P t) x (mfderiv IA IA (e.symm : A₂→N) z u) := by
      have H₁ := mfderiv_comp_apply (I:=IA) (I':=IA) (I'':=IA)
        (f:=τ) (g:=(e.symm : A₂→N)) z ((eb _ τT).mdifferentiableAt (by simp))
        (cτ.mdifferentiableAt (by simp)) u
      rw [mfderiv_eq_fderiv] at H₁
      have H₂ := mfderiv_comp_apply (I:=IA) (I':=IA) (I'':=IA)
        (f:=(e.symm : A₂→N)) (g:=P t) z ((ind t).mdifferentiable (by simp) x)
        ((eb _ Z).mdifferentiableAt (by simp)) u
      exact H₁.symm.trans ((DFunLike.congr_fun (eq.mfderiv_eq (I:=IA) (I':=IA)) u).trans H₂)
    have der (u : A₂) : fderiv ℝ τ z u=fderiv ℝ φ (t,z) (0,u) := by
      let I : A₂→L[ℝ](ℝ×A₂) := ContinuousLinearMap.inr ℝ ℝ A₂
      have J : HasFDerivAt (fun y : A₂=>(t,y)) I z := by
        have H : HasFDerivAt (fun y : A₂=>(t,0)+I y) I z := I.hasFDerivAt.const_add (t,0)
        exact H.congr_of_eventuallyEq (Eventually.of_forall (fun y=>by
          change (t,y)=(t,0)+(0,y)
          simp))
      exact DFunLike.congr_fun (((jointSmooth t z Z T).differentiableAt
        (by simp)).hasFDerivAt.comp z J).fderiv u
    change g (τ z) (fderiv ℝ φ (t,z) (0,v)) (fderiv ℝ φ (t,z) (0,w))=g z v w
    rw [←der v,←der w,←back _ τT,←back _ Z,col,col]
    simpa only [τx] using geo t x (mfderiv IA IA (e.symm : A₂→N) z v)
      (mfderiv IA IA (e.symm : A₂→N) z w)
  apply c30rTod5_the_same_physical_product_angle_and_its_actual_written_flow_produce_its_native_euclidean_area_primitive V Vo Vc φ g
  · intro z Z
    exact (incoming z (Vt Z)).mono (fun s h=>(jointSmooth s z (Vt Z) h).of_le (by simp))
  · exact fun z Z v w=>(sm z (Vt Z) v w).differentiableAt (by simp)
  · intro z Z v w
    rw [←back z (Vt Z),←back z (Vt Z)]
    exact sym _ _ _
  · intro z Z v v₀
    rw [←back z (Vt Z)]
    apply pos
    intro nv
    apply v₀
    let d : TangentSpace IA (e.symm z)→L[ℝ]TangentSpace IA z :=
      mfderiv IA IA (e : N→A₂) (e.symm z)
    have T : mfderiv IA IA (e.symm : A₂→N) z v=(0 : TangentSpace IA (e.symm z)) := nv
    exact (chartInv z (Vt Z) v).symm.trans ((congrArg d T).trans d.map_zero)
  · intro z Z
    filter_upwards [e.open_target.eventually_mem (Vt Z)] with y Y
    change e (P 0 (e.symm y))=y
    rw [P₀,e.right_inv Y]
  · exact fun z Z v w=>phys z (Vt Z) v w


/-- Fixed angular column change preserving the two original written coordinates. -/
def c30rTod5SamePhysicalProductAngles : A₂≃L[ℝ]E₂ where
  toFun := c30rTod5WriteSameProductAngle
  invFun := c30rTod5ReadSameProductAngle
  left_inv := c30rTod5_read_write_same_product_angle
  right_inv := c30rTod5_write_read_same_product_angle
  map_add' := map_add _
  map_smul' := map_smul _
  continuous_toFun := c30rTod5WriteSameProductAngle.continuous
  continuous_invFun := c30rTod5ReadSameProductAngle.continuous

/-- An honest shrink of the native angle chart, with its own original inverse. -/
def c30rTod5PhysicalConvexAngularChart {C : Type*} [TopologicalSpace C] [ChartedSpace A₂ C]
    (i : C) (V : Opens A₂) : OpenPartialHomeomorph C E₂ :=
  ((chartAt A₂ i).trans (OpenPartialHomeomorph.ofSet (V : Set A₂) V.isOpen)).trans
    c30rTod5SamePhysicalProductAngles.toHomeomorph.toOpenPartialHomeomorph

private theorem productAngleFullSmoothFromFourOriginalSlots
    (g : A₂→A₂→L[ℝ]A₂→L[ℝ]ℝ) (x : A₂)
    (rows : ∀ a b,ContDiffAt ℝ ∞ (fun s=>g s a b) x) : ContDiffAt ℝ ∞ g x := by
  letI : NormedSpace ℝ (A₂→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedSpace ℝ (A₂→L[ℝ]A₂→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace
  let p := ContinuousLinearMap.fst ℝ ℝ ℝ
  let q := ContinuousLinearMap.snd ℝ ℝ ℝ
  let e : A₂ := (1,0)
  let v : A₂ := (0,1)
  let X := p.smulRight p
  let Y := p.smulRight q
  let Z := q.smulRight p
  let W := q.smulRight q
  have expand (u : A₂) : u=u.1 • e+u.2 • v := by
    apply Prod.ext <;> simp [e,v]
  have formula : g=fun y=> g y e e • X+g y e v • Y+g y v e • Z+g y v v • W := by
    funext y
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change g y a b=_
    conv_lhs => rw [expand a,expand b]
    have pR (w : A₂) : p w=w.1 := rfl
    have qR (w : A₂) : q w=w.2 := rfl
    simp only [X,Y,Z,W,ContinuousLinearMap.smulRight_apply,pR,qR,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,map_add,map_smul,smul_eq_mul]
    ring
  rw [formula]
  have h (a b : A₂) (L : A₂→L[ℝ]A₂→L[ℝ]ℝ) :
      ContDiffAt ℝ ∞ (fun y=>g y a b • L) x := (rows a b).smul contDiffAt_const
  exact (((h e e X).add (h e v Y)).add (h v e Z)).add (h v v W)

private theorem chartTangentReturnsOnTheSamePhysicalAngles
    {C : Type*} [TopologicalSpace C] [ChartedSpace A₂ C] [IsManifold IA ∞ C]
    (i x : C) (X : x∈(chartAt A₂ i).source) (v : A₂) :
    mfderiv IA IA (chartAt A₂ i).symm (chartAt A₂ i x)
      (mfderiv IA IA (chartAt A₂ i) x v)=v := by
  let e := chartAt A₂ i
  have a : MDifferentiableAt IA IA e x :=
    ((contMDiffOn_chart (I:=IA) (n:=∞) (x:=i)).contMDiffAt (e.open_source.mem_nhds X)).mdifferentiableAt (by simp)
  have b : MDifferentiableAt IA IA e.symm (e x) :=
    ((contMDiffOn_chart_symm (I:=IA) (n:=∞) (x:=i)).contMDiffAt (e.open_target.mem_nhds (e.map_source X))).mdifferentiableAt (by simp)
  have h : (e.symm : A₂→C)∘e=ᶠ[𝓝 x] id :=
    (e.open_source.eventually_mem X).mono (fun y Y=>e.left_inv Y)
  have r := h.mfderiv_eq (I:=IA) (I':=IA)
  rw [mfderiv_id] at r
  exact (mfderiv_comp_apply (I:=IA) (I':=IA) (I'':=IA) (f:=(e : C→A₂))
    (g:=(e.symm : A₂→C)) x b a v).symm.trans (DFunLike.congr_fun r v)

/-- The original angular action on this actual carrier, with its physical
metric read in its original product charts, supplies the full inputs for
the period argument except for the orientation and true singular cycles.
The auxiliary local charts only shrink by open convex balls and change
the two written columns linearly. -/
theorem c30rTod5_the_same_product_angular_flow_produces_full_original_convex_rooms_in_their_euclidean_columns
    {C : Type*} [TopologicalSpace C] [ChartedSpace A₂ C] [IsManifold IA ∞ C]
    (P : ℝ→C→C) (P₀ : ∀ x,P 0 x=x)
    (flow : ContMDiff (RModel.prod IA) IA ∞ (fun z : ℝ×C=>P z.1 z.2))
    (γ : C→A₂→L[ℝ]A₂→L[ℝ]ℝ) (g : C→A₂→A₂→L[ℝ]A₂→L[ℝ]ℝ)
    (geo : ∀ t x,∀ v w : TangentSpace IA x,
      γ (P t x) (mfderiv IA IA (P t) x v) (mfderiv IA IA (P t) x w)=γ x v w)
    (back : ∀ i z,z∈(chartAt A₂ i).target→∀ v w : A₂,
      γ ((chartAt A₂ i).symm z) (mfderiv IA IA (chartAt A₂ i).symm z v)
        (mfderiv IA IA (chartAt A₂ i).symm z w)=g i z v w)
    (sym : ∀ x v w,γ x v w=γ x w v)
    (pos : ∀ x v,v≠0→0<γ x v v)
    (sm : ∀ i z,z∈(chartAt A₂ i).target→∀ v w : A₂,ContDiffAt ℝ ∞ (fun a=>g i a v w) z) :
    let IE := 𝓘(ℝ,E₂)
    ∃ e : C→OpenPartialHomeomorph C E₂,
      (∀ i,i∈(e i).source) ∧ (∀ i,Convex ℝ (e i).target) ∧
      (∀ i,ContMDiffOn IA IE ∞ (e i) (e i).source) ∧
      (∀ i,ContMDiffOn IE IA ∞ (e i).symm (e i).target) ∧
      ∃ R : ∀ i, KNActualHorizonAngularKillingRoom (e i).target,
        (∀ i x,x∈(e i).source→HasDerivAt (fun t:ℝ=>e i (P t x))
            (c30rTod5NativeAreaVelocity (R i) (e i x)) 0) ∧
        (∀ i z,z∈(e i).target→∀ k l,
          let D := mfderiv IE IA (e i).symm z
          c30rTod5NativeAngularGram (R i) z k l=
            γ ((e i).symm z) (D (knActualAngularAxis k)) (D (knActualAngularAxis l))) ∧
      (∀ i x,x∈(chartAt A₂ i).source→∀ v w,
        γ x v w=g i (chartAt A₂ i x) (mfderiv IA IA (chartAt A₂ i) x v)
          (mfderiv IA IA (chartAt A₂ i) x w)) ∧
      (∀ i z,z∈(chartAt A₂ i).target→ContDiffAt ℝ ∞ (g i) z) := by
  intro IE
  classical
  let c := fun i : C=>chartAt A₂ i
  let F := c30rTod5SamePhysicalProductAngles
  let K := c30rTod5ReadSameProductAngle
  let J := c30rTod5WriteSameProductAngle
  have cS (i : C) : i∈(c i).source := mem_chart_source _ _
  have cT (i : C) : c i i∈(c i).target := (c i).map_source (cS i)
  have ball (i : C) : ∃r>0,Metric.ball (c i i) r⊆(c i).target :=
    Metric.isOpen_iff.mp (c i).open_target _ (cT i)
  choose r rp rt using ball
  let V (i : C) : Opens A₂ := ⟨Metric.ball (c i i) (r i),Metric.isOpen_ball⟩
  let e := fun i=>c30rTod5PhysicalConvexAngularChart i (V i)
  have VS (i : C) : c i i∈V i := Metric.mem_ball_self (rp i)
  have own (i : C) : i∈(e i).source := ⟨⟨cS i,VS i⟩,mem_univ _⟩
  have eT (i : C) : (e i).target=K ⁻¹' (V i : Set A₂) := by
    ext z
    constructor
    · exact fun Z=>Z.2.1
    · exact fun Z=>⟨mem_univ _,⟨Z,rt i Z⟩⟩
  have Tconv (i : C) : Convex ℝ (e i).target := by
    rw [eT]
    exact (convex_ball _ _).linear_preimage K.toLinearMap
  have useF : ContMDiff IA IE ∞ (F : A₂→E₂) := contMDiff_iff_contDiff.mpr F.contDiff
  have useK : ContMDiff IE IA ∞ (F.symm : E₂→A₂) := contMDiff_iff_contDiff.mpr F.symm.contDiff
  have ef (i : C) : ContMDiffOn IA IE ∞ (e i) (e i).source := by
    intro x X
    have a : x∈(c i).source := X.1.1
    exact (useF.contMDiffAt.comp x ((contMDiffOn_chart (I:=IA) (x:=i)).contMDiffAt
      ((c i).open_source.mem_nhds a))).contMDiffWithinAt
  have eb (i : C) : ContMDiffOn IE IA ∞ (e i).symm (e i).target := by
    intro z Z
    have a : K z∈(c i).target := rt i (Z.2.1)
    exact (((contMDiffOn_chart_symm (I:=IA) (x:=i)).contMDiffAt
      ((c i).open_target.mem_nhds a)).comp z useK.contMDiffAt).contMDiffWithinAt
  have move (t : ℝ) : ContMDiff IA IA ∞ (P t) :=
    flow.comp (contMDiff_const.prodMk contMDiff_id)
  have get (i : C) : ∃ R : KNActualHorizonAngularKillingRoom (e i).target,
    (∀ z∈(e i).target,
      R.E z=g i (K z) (1,0) (1,0) ∧ R.F z=g i (K z) (1,0) (0,1) ∧
      R.G z=g i (K z) (0,1) (0,1) ∧
      (R.u z,R.v z)=c30rTod5PhysicalChartAngularVelocity
        (fun w:ℝ×A₂=>c i (P w.1 ((c i).symm w.2))) (K z)) := by
    obtain ⟨U,R,_⟩ := c30rTod5_one_actual_native_written_angular_flow_pays_its_convex_area_primitive
      P P₀ flow move γ (g i) geo i (back i) sym pos (sm i) (V i) (V i).isOpen
      (convex_ball _ _) (rt i)
    rw [eT i]
    exact ⟨U,R⟩
  choose R Rread using get
  have Kaxis (k : Fin 2) : K (knActualAngularAxis k)=(if k=0 then (1,0) else (0,1)) := by
    fin_cases k <;> rfl
  have eb' (i : C) (z : E₂) (Z : z∈(e i).target) (w : E₂) :
      mfderiv IE IA (e i).symm z w=mfderiv IA IA (c i).symm (K z) (K w) := by
    have cs : ContMDiffAt IA IA ∞ (c i).symm (K z) :=
      (contMDiffOn_chart_symm (I:=IA) (x:=i)).contMDiffAt
        ((c i).open_target.mem_nhds (rt i Z.2.1))
    have T := mfderiv_comp_apply (I:=IE) (I':=IA) (I'':=IA)
      (f:=(K : E₂→A₂)) (g:=((c i).symm : A₂→C)) z
      (cs.mdifferentiableAt (by simp)) ((useK.mdifferentiable (by simp)) z) w
    rw [mfderiv_eq_fderiv,K.hasFDerivAt.fderiv] at T
    exact T
  refine ⟨e,own,Tconv,ef,eb,R,?_,?_,?_,fun i z Z=>productAngleFullSmoothFromFourOriginalSlots (g i) z (sm i z Z)⟩
  · intro i x X
    let z := e i x
    let φ : ℝ×A₂→A₂ := fun w=>c i (P w.1 ((c i).symm w.2))
    have Z := (e i).map_source X
    have xC : x∈(c i).source := X.1.1
    have zz : K z=c i x := F.symm_apply_apply _
    have dh : HasDerivAt (fun t:ℝ=>φ (t,K z)) (c30rTod5PhysicalChartAngularVelocity φ (K z)) 0 := by
      let aux : ℝ→L[ℝ](ℝ×A₂) := ContinuousLinearMap.inl ℝ ℝ A₂
      have v : HasFDerivAt (fun t : ℝ=>(t,K z)) aux 0 := by
        have a : HasFDerivAt (fun t : ℝ=>(0,K z)+aux t) aux 0 := aux.hasFDerivAt.const_add _
        exact a.congr_of_eventuallyEq (Eventually.of_forall (fun t=>by
          change (t,K z)=(0,K z)+(t,0)
          simp))
      let Iw := 𝓘(ℝ,ℝ×A₂)
      have f₁ : ContMDiffAt Iw RModel ∞ (fun w:ℝ×A₂=>w.1) (0,K z) :=
        contMDiffAt_iff_contDiffAt.mpr (ContinuousLinearMap.fst ℝ ℝ A₂).contDiff.contDiffAt
      have f₂ : ContMDiffAt Iw IA ∞ (fun w:ℝ×A₂=>w.2) (0,K z) :=
        contMDiffAt_iff_contDiffAt.mpr (ContinuousLinearMap.snd ℝ ℝ A₂).contDiff.contDiffAt
      have iC : ContMDiffAt IA IA ∞ ((c i).symm : A₂→C) (K z) :=
        (contMDiffOn_chart_symm (I:=IA) (n:=∞) (x:=i)).contMDiffAt
        ((c i).open_target.mem_nhds (rt i Z.2.1))
      have id : ContMDiffAt Iw IA ∞ (fun w:ℝ×A₂=>(c i).symm w.2) (0,K z) := iC.comp (0,K z) f₂
      have pRead : ContMDiffAt Iw IA ∞ (fun w:ℝ×A₂=>P w.1 ((c i).symm w.2)) (0,K z) :=
        flow.contMDiffAt.comp (0,K z) (f₁.prodMk id)
      have X : P 0 ((c i).symm (K z))∈(c i).source := (P₀ _).symm ▸ (c i).map_target (rt i Z.2.1)
      have f : ContMDiffAt Iw IA ∞ φ (0,K z) :=
        ((contMDiffOn_chart (I:=IA) (x:=i)).contMDiffAt ((c i).open_source.mem_nhds X)).comp (0,K z) pRead
      have Fd : DifferentiableAt ℝ φ ((fun t : ℝ=>(t,K z)) 0) := f.contDiffAt.differentiableAt (by simp)
      exact (Fd.hasFDerivAt.comp 0 v).hasDerivAt
    have h : HasDerivAt (fun t:ℝ=>e i (P t x))
        (J (c30rTod5PhysicalChartAngularVelocity φ (K z))) 0 := by
      have eq : (fun t:ℝ=>e i (P t x))=J∘(fun t:ℝ=>φ (t,K z)) := by
        funext t
        change J (c i (P t x))=J (c i (P t ((c i).symm (K z))))
        rw [zz,(c i).left_inv xC]
      rw [eq]
      exact J.hasFDerivAt.comp_hasDerivAt 0 dh
    have a : c30rTod5NativeAreaVelocity (R i) z=J (c30rTod5PhysicalChartAngularVelocity φ (K z)) := by
      rw [←(Rread i z Z).2.2.2]
      rfl
    exact a ▸ h
  · intro i z Z k l
    have G := Rread i z Z
    change c30rTod5NativeAngularGram (R i) z k l=
      γ ((c i).symm (K z)) (mfderiv IE IA ((e i).symm : E₂→C) z (knActualAngularAxis k))
        (mfderiv IE IA ((e i).symm : E₂→C) z (knActualAngularAxis l))
    rw [eb' i z Z (knActualAngularAxis k),eb' i z Z (knActualAngularAxis l),back i (K z) (rt i Z.2.1)]
    fin_cases k <;> fin_cases l
    · change (R i).E z=g i (K z) (1,0) (1,0)
      exact G.1
    · change (R i).F z=g i (K z) (1,0) (0,1)
      exact G.2.1
    · change (R i).F z=g i (K z) (0,1) (1,0)
      exact G.2.1.trans ((back i (K z) (rt i Z.2.1) (1,0) (0,1)).symm.trans
        ((sym _ _ _).trans (back i (K z) (rt i Z.2.1) (0,1) (1,0))))
    · change (R i).G z=g i (K z) (0,1) (0,1)
      exact G.2.2.1

  · intro i x X v w
    have q := back i (c i x) ((c i).map_source X)
      (mfderiv IA IA (c i) x v) (mfderiv IA IA (c i) x w)
    rw [chartTangentReturnsOnTheSamePhysicalAngles i x X,chartTangentReturnsOnTheSamePhysicalAngles i x X,(c i).left_inv X] at q
    exact q

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_same_product_angular_flow_produces_full_original_convex_rooms_in_their_euclidean_columns
