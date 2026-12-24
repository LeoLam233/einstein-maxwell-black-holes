import C30RTod5TheFourTrueWrittenAngularMetricCoefficientsGiveSmoothnessOfTheEntireNativeBilinearCapScreenR4
import C30RTod5ThePhysicalAngularGeneratorOfTheActualStationaryMotionIsSmoothInEveryOneOfItsSameTerminalChartsR4

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,E)
variable {C:Type*}[TopologicalSpace C][ChartedSpace E C][IsManifold I₂ ∞ C]

def c30rTod5LiteralAngularGramWrittenIn (γ:C→E→L[ℝ]E→L[ℝ]ℝ)
    (e:OpenPartialHomeomorph C E) (z:E):E→L[ℝ]E→L[ℝ]ℝ:=
  let L:E→L[ℝ]E:=mfderiv I₂ I₂ e.symm z
  (γ (e.symm z)).bilinearComp L L

/-- The only fields read by the physical stationary cap. A vector is
a genuine tangent vector to the very same terminal angular manifold.
Scalar parameter dependence and the signed radial coordinate are supplied
later by the single real stationary-family filling. -/
structure C30RTod5FixedNativePhysicalTerminalCapAngles (C:Type*)
    [TopologicalSpace C][ChartedSpace E C] where
  Γ : C→ℝ
  γ : C→E→L[ℝ]E→L[ℝ]ℝ
  Y : (y:C)→TangentSpace I₂ y
  W : (y:C)→TangentSpace I₂ y
  positive : ∀y,0<Γ y ∧ (∀u v,γ y u v=γ y v u) ∧ ∀u,u≠0→0<γ y u u
  smooth : ∀ (e:OpenPartialHomeomorph C E),
    ContMDiffOn I₂ I₂ ∞ e e.source→ContMDiffOn I₂ I₂ ∞ e.symm e.target→
    ContDiffOn ℝ ∞ (Γ∘e.symm) e.target ∧
    ContDiffOn ℝ ∞ (c30rTod5LiteralAngularGramWrittenIn γ e) e.target ∧
    ContDiffOn ℝ ∞ (fun z=>mfderiv I₂ I₂ e (e.symm z) (Y (e.symm z))) e.target ∧
    ContDiffOn ℝ ∞ (fun z=>mfderiv I₂ I₂ e (e.symm z) (W (e.symm z))) e.target

/-- Smoothness of the intrinsic physical metric need only be checked
on its native manifold chart. Reexpress that very metric in an arbitrary
true filling chart, rather than requiring the horizon and filling to
write the same coordinates. -/
theorem c30rTod5_same_true_native_screen_is_smooth_in_every_actual_filling_chart
    (γ:C→E→L[ℝ]E→L[ℝ]ℝ)
    (g:∀ (x:C) (z:E),z∈(chartAt E x).target→∀u v:E,
      let d:E→E→L[ℝ]E:=fun q:E=>mfderiv I₂ I₂ (chartAt E x).symm q
      ContDiffAt ℝ ∞ (fun q=>γ ((chartAt E x).symm q) (d q u) (d q v)) z)
    (e:OpenPartialHomeomorph C E)
    (es:ContMDiffOn I₂ I₂ ∞ e e.source)(ei:ContMDiffOn I₂ I₂ ∞ e.symm e.target):
    ContDiffOn ℝ ∞ (c30rTod5LiteralAngularGramWrittenIn γ e) e.target:=by
  let G := c30rTod5LiteralAngularGramWrittenIn γ e
  have slot (u v:E):ContDiffOn ℝ ∞ (fun z=>G z u v) e.target:=by
    intro z Z
    let x:=e.symm z
    let c:=chartAt E x
    let σ:E→E:=c ∘ e.symm
    let U:=e.target∩e.symm ⁻¹' c.source
    have X:x∈c.source:=mem_chart_source E x
    have ZU:z∈U:=⟨Z,X⟩
    have Uo:IsOpen U:=e.continuousOn_symm.isOpen_inter_preimage e.open_target c.open_source
    have ss:ContMDiffOn I₂ I₂ ∞ σ U:=
      (contMDiffOn_chart (I:=I₂) (n:=∞) (x:=x)).comp (ei.mono inter_subset_left) (fun w W=>W.2)
    have sub:MapsTo σ U c.target:=fun q Q=>c.map_source Q.2
    let Gc := c30rTod5LiteralAngularGramWrittenIn γ c
    have Cg:ContDiffOn ℝ ∞ Gc c.target:=
      c30rTod5_a_smooth_four_slot_original_angular_metric_is_smooth_as_its_actual_cap_bilinear_form Gc c.target
        (fun q Q=>(g x q Q _ _).contDiffWithinAt)
        (fun q Q=>(g x q Q _ _).contDiffWithinAt)
        (fun q Q=>(g x q Q _ _).contDiffWithinAt)
        (fun q Q=>(g x q Q _ _).contDiffWithinAt)
    have fs:ContDiffOn ℝ ∞ σ U:=contMDiffOn_iff_contDiffOn.mp ss
    have ds:ContDiffOn ℝ ∞ (fderiv ℝ σ) U:=fs.fderiv_of_isOpen Uo (m:=∞) (by simp)
    have s₀:ContDiffOn ℝ ∞ (fun q=>Gc (σ q) (fderiv ℝ σ q u) (fderiv ℝ σ q v)) U:=
      (((Cg.comp fs sub).clm_apply (ds.clm_apply contDiffOn_const)).clm_apply (ds.clm_apply contDiffOn_const))
    have sm:ContDiffAt ℝ ∞ (fun q=>Gc (σ q) (fderiv ℝ σ q u) (fderiv ℝ σ q v)) z:=
      s₀.contDiffAt (Uo.mem_nhds ZU)
    have loc:(fun q=>Gc (σ q) (fderiv ℝ σ q u) (fderiv ℝ σ q v))=ᶠ[𝓝 z](fun q=>G q u v):=by
      filter_upwards [Uo.mem_nhds ZU] with q Q
      have cf:c.symm (σ q)=e.symm q:=c.left_inv Q.2
      have idf:(c.symm∘σ:E→C)=ᶠ[𝓝 q] (e.symm:E→C):=
        (Uo.eventually_mem Q).mono (fun w W=>c.left_inv W.2)
      have ci:=((contMDiffOn_chart_symm (I:=I₂) (n:=∞) (x:=x)).contMDiffAt (c.open_target.mem_nhds (sub Q))).mdifferentiableAt (by simp)
      have si:=(ss.contMDiffAt (Uo.mem_nhds Q)).mdifferentiableAt (by simp)
      have d(a:E):mfderiv I₂ I₂ c.symm (σ q) (fderiv ℝ σ q a)=mfderiv I₂ I₂ e.symm q a:=by
        have K:=mfderiv_comp_apply (I:=I₂) (I':=I₂) (I'':=I₂) q ci si a
        rw [idf.mfderiv_eq,mfderiv_eq_fderiv] at K
        exact K.symm
      change γ (c.symm (σ q)) (mfderiv I₂ I₂ c.symm (σ q) (fderiv ℝ σ q u))
        (mfderiv I₂ I₂ c.symm (σ q) (fderiv ℝ σ q v)) =
        γ (e.symm q) (mfderiv I₂ I₂ e.symm q u) (mfderiv I₂ I₂ e.symm q v)
      exact (congrArg (fun y:C=>γ y (mfderiv I₂ I₂ c.symm (σ q) (fderiv ℝ σ q u))
        (mfderiv I₂ I₂ c.symm (σ q) (fderiv ℝ σ q v))) cf).trans
        (congrArg₂ (fun a b:E=>γ (e.symm q) a b) (d u) (d v))
    exact (sm.congr_of_eventuallyEq loc.symm).contDiffWithinAt
  exact c30rTod5_a_smooth_four_slot_original_angular_metric_is_smooth_as_its_actual_cap_bilinear_form
    G e.target (slot _ _) (slot _ _) (slot _ _) (slot _ _)

/-- The four unscaled fields and both signed speeds are taken from
these particular original actions, not from an auxiliary rotation.
When time orientation reverses, both actual drift columns reverse. -/
def C30RTod5FixedNativePhysicalTerminalCapAngles.ofActualAngularActions
    (Γ:C→ℝ)(γ:C→E→L[ℝ]E→L[ℝ]ℝ)
    (positive:∀y,0<Γ y ∧ (∀u v,γ y u v=γ y v u) ∧ ∀u,u≠0→0<γ y u u)
    (gs:ContMDiff I₂ RModel ∞ Γ)
    (gr:∀ (x:C) (z:E),z∈(chartAt E x).target→∀u v:E,
      let d:E→E→L[ℝ]E:=fun q:E=>mfderiv I₂ I₂ (chartAt E x).symm q
      ContDiffAt ℝ ∞ (fun q=>γ ((chartAt E x).symm q) (d q u) (d q v)) z)
    (P Q:ℝ→C→C)(p₀:∀y,P 0 y=y)(q₀:∀y,Q 0 y=y)
    (ps:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×C=>P z.1 z.2))
    (qs:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×C=>Q z.1 z.2))
    (sgn:ℝ):
    C30RTod5FixedNativePhysicalTerminalCapAngles C where
  Γ:=Γ
  γ:=γ
  Y:=fun y=>sgn • mfderiv RModel I₂ (fun t=>P t y) 0 (1:ℝ)
  W:=fun y=>sgn • mfderiv RModel I₂ (fun t=>Q t y) 0 (1:ℝ)
  positive:=positive
  smooth e eS eI:=by
    refine ⟨contMDiffOn_iff_contDiffOn.mp (gs.comp_contMDiffOn eI),
      c30rTod5_same_true_native_screen_is_smooth_in_every_actual_filling_chart γ gr e eS eI,?_,?_⟩
    · have h:= (contDiffOn_const (c:=sgn)).smul
        (c30rTod5_the_original_stationary_angular_generator_has_a_smooth_written_value_in_each_actual_cap_chart P p₀ ps e eS eI)
      exact h.congr (fun z _=>map_smul _ _ _)
    · have h:= (contDiffOn_const (c:=sgn)).smul
        (c30rTod5_the_original_stationary_angular_generator_has_a_smooth_written_value_in_each_actual_cap_chart Q q₀ qs e eS eI)
      exact h.congr (fun z _=>map_smul _ _ _)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_same_true_native_screen_is_smooth_in_every_actual_filling_chart
#print axioms EMClassification.Tod4.C30RTod5FixedNativePhysicalTerminalCapAngles.ofActualAngularActions
