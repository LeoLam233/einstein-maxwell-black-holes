import integration_tod3.SpinActualNativeNormalSpinFrame

/-! The physical orthonormalization never loses a derivative on the
original asymptotically Euclidean end. Work with the actual nine
scalar metric slots and their true Fréchet derivative. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

abbrev SpinMetricSlots := Ix3→Ix3→ℝ
def actualSpinMetricOfSlots (g : SpinMetricSlots) : SpinRealMatrix := fun i j=>g i j
def actualSpinIdentitySlots : SpinMetricSlots := fun i j=>(1:SpinRealMatrix) i j

def actualSpinMetricSlotCLM (i j : Ix3) : SpinMetricSlots→L[ℝ]ℝ :=
  (ContinuousLinearMap.proj j : Tangent→L[ℝ]ℝ).comp (ContinuousLinearMap.proj i)

theorem actual_spin_coframe_smooth_at_identity_slots (a b : Ix3) :
    ContDiffAt ℝ ∞ (fun g : SpinMetricSlots=>actualSpinCoframe (actualSpinMetricOfSlots g) a b)
      actualSpinIdentitySlots := by
  let x := actualSpinIdentitySlots
  let g := actualSpinMetricOfSlots
  let p := fun v=>cholP (g v)
  let q := fun v=>cholQ (g v)
  let r := fun v=>cholR (g v)
  let s := fun v=>cholS (g v)
  let u := fun v=>cholU (g v)
  let w := fun v=>cholW (g v)
  have h (i j : Ix3) : ContDiffAt ℝ ∞ (fun v=>g v i j) x :=
    (actualSpinMetricSlotCLM i j).contDiff.contDiffAt
  have xi : g x=1 := rfl
  have a0 : g x 0 0≠0 := by rw [xi]; simp
  have p0 : p x≠0 := by simp [p,xi,cholP]
  have s20 : cholS2 (g x)≠0 := by simp [xi,cholS2,cholQ,cholP]
  have s0 : s x≠0 := by simpa only [s,cholS,Real.sqrt_ne_zero'] using
    (show 0<cholS2 (g x) by simp [xi,cholS2,cholQ,cholP])
  have w20 : cholW2 (g x)≠0 := by simp [xi,cholW2,cholR,cholU,cholS,cholS2,cholQ,cholP]
  have hp : ContDiffAt ℝ ∞ p x := (h 0 0).sqrt a0
  have hq : ContDiffAt ℝ ∞ q x := (h 0 1).div hp p0
  have hr : ContDiffAt ℝ ∞ r x := (h 0 2).div hp p0
  have hs : ContDiffAt ℝ ∞ s x := ((h 1 1).sub (hq.pow 2)).sqrt s20
  have hu : ContDiffAt ℝ ∞ u x := ((h 1 2).sub (hq.mul hr)).div hs s0
  have hw : ContDiffAt ℝ ∞ w x := (((h 2 2).sub (hr.pow 2)).sub (hu.pow 2)).sqrt w20
  fin_cases a <;> fin_cases b <;>
    first | exact hp | exact hq | exact hr | exact hs | exact hu | exact hw | exact contDiffAt_const

theorem actual_smooth_scalar_jet_bound_near
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E→ℝ) (x : E) (h : ContDiffAt ℝ ∞ f x) :
    ∃ C>0, ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖≤C := by
  let C := ‖fderiv ℝ f x‖+1
  have Cp : 0<C := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have H₁ : ContDiffAt ℝ 1 f x := h.of_le (by simp)
  have Y := H₁.eventually (by simp)
  have F : ContinuousAt (fun y=>‖fderiv ℝ f y‖) x :=
    (h.continuousAt_fderiv (by simp)).norm
  have N : ∀ᶠ y in 𝓝 x,‖fderiv ℝ f y‖<C :=
    F.eventually (gt_mem_nhds (show ‖fderiv ℝ f x‖<C from lt_add_one _))
  refine ⟨C,Cp,?_⟩
  filter_upwards [Y,N] with y yy yn
  exact ⟨yy.differentiableAt (by simp),yn.le⟩

theorem actual_native_asymptotic_coframe_derivative
    {I : Type*} {l : Filter I}
    (h : SpatialCov2) (p : I→SpaceModel)
    (near : Tendsto (fun k i j=>h (p k) i j) l (𝓝 actualSpinIdentitySlots))
    (hd : ∀ k,DifferentiableAt ℝ (fun y i j=>h y i j) (p k)) (a b : Ix3) :
    ∃ C>0, ∀ᶠ k in l,∀ i,
      |actualNativeSpinPartialMatrix (fun y=>actualSpinCoframe (h y)) i (p k) a b|≤
      C*‖fderiv ℝ (fun y i j=>h y i j) (p k) (endUnitAxis i)‖ := by
  let q := fun g : SpinMetricSlots=>actualSpinCoframe (actualSpinMetricOfSlots g) a b
  let A := fun (y : SpaceModel) (i j : Ix3)=>h y i j
  have fq : ContDiffAt ℝ ∞ q actualSpinIdentitySlots := actual_spin_coframe_smooth_at_identity_slots a b
  obtain ⟨C,Cp,BC⟩ := actual_smooth_scalar_jet_bound_near q actualSpinIdentitySlots fq
  refine ⟨C,Cp,?_⟩
  filter_upwards [near.eventually BC] with k hk i
  have Q := hk.1.hasFDerivAt.comp (p k) (hd k).hasFDerivAt
  change HasFDerivAt (fun y=>actualSpinCoframe (h y) a b)
    ((fderiv ℝ q (A (p k))).comp (fderiv ℝ A (p k))) (p k) at Q
  change |fderiv ℝ (fun y=>actualSpinCoframe (h y) a b) (p k) (endUnitAxis i)|≤_
  rw [Q.fderiv,ContinuousLinearMap.comp_apply,←Real.norm_eq_abs]
  exact ((fderiv ℝ q (A (p k))).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hk.2 (norm_nonneg _))

#print axioms actual_spin_coframe_smooth_at_identity_slots
#print axioms actual_smooth_scalar_jet_bound_near
#print axioms actual_native_asymptotic_coframe_derivative
end
end EMClassification.Tod3.SpinClifford
