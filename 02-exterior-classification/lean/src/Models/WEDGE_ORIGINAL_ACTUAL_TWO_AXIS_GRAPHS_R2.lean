import TOD2_WEDGE_ORIGINAL_EDGE_SMOOTH_IMPLICIT_GAP_R2
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! C30R L1866–1873: in the same normal plane the two axes of the
closed exterior quadrant cut out two implicit smooth graphs.
Their maximum is the actual visible edge. The full interval between
the axes is not replaced by a single presumed differentiable edge. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
variable {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem original_axis_zero_is_produced_implicitly
    (d:Y×ℝ→ℝ) (p:Y) (z:ℝ) (h:d (p,z)=0)
    (dC:ContDiffAt ℝ ∞ d (p,z))
    (transverse:fderiv ℝ d (p,z) (0,1)≠0) :
    ∃ a:Y→ℝ,a p=z ∧ ContDiffAt ℝ ∞ a p ∧ ∀ᶠ y in 𝓝 p,d (y,a y)=0 := by
  let q : Y×ℝ := (p,z)
  let c : ℝ := fderiv ℝ d q (0,1)
  have c0 : c≠0 := transverse
  let L : ℝ→L[ℝ]ℝ := c • ContinuousLinearMap.id ℝ ℝ
  let J : ℝ→L[ℝ]ℝ := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let E : ℝ≃L[ℝ]ℝ := ContinuousLinearEquiv.equivOfInverse L J
    (fun x=>by change c⁻¹*(c*x)=x;field_simp)
    (fun x=>by change c*(c⁻¹*x)=x;field_simp)
  have V : (fderiv ℝ d q).comp (ContinuousLinearMap.inr ℝ Y ℝ)=L := by
    apply ContinuousLinearMap.ext
    intro t
    change fderiv ℝ d q (0,t)=c*t
    rw [show ((0,t):Y×ℝ)= t • ((0,1):Y×ℝ) by simp,map_smul,smul_eq_mul]
    exact mul_comm _ _
  have inv : ((fderiv ℝ d q).comp (ContinuousLinearMap.inr ℝ Y ℝ)).IsInvertible := by
    rw [V]
    exact ⟨E,rfl⟩
  have reg : ContDiffAt ℝ ∞ d q := dC
  let B := reg.implicitFunction (by decide) inv
  have BC : ContDiffAt ℝ ∞ B p := reg.contDiffAt_implicitFunction _ _
  have eq : ∀ᶠ w in 𝓝 q,d w=d q ↔ B w.1=w.2 :=
    reg.eventually_apply_eq_iff_implicitFunction _ _
  have B0 : B p=z := eq.self_of_nhds.mp rfl
  have path : ContinuousAt (fun y=>(y,B y)) p := continuousAt_id.prodMk BC.continuousAt
  have near : Filter.Tendsto (fun y=>(y,B y)) (𝓝 p) (𝓝 q) := by simpa only [B0] using path.tendsto
  refine ⟨B,B0,BC,?_⟩
  filter_upwards [near.eventually eq] with y hy
  exact (hy.mpr rfl).trans h

theorem original_spacelike_cut_builds_two_smooth_axis_levels
    (f:Y×ℝ→ℝ) (p:Y) (f0:f (p,0)=0)
    (C:ContDiffAt ℝ ∞ f (p,0))
    (sp:|fderiv ℝ f (p,0) (0,1)|<1) :
    ∃ a b:Y→ℝ,a p=0 ∧ b p=0 ∧ ContDiffAt ℝ ∞ a p ∧ ContDiffAt ℝ ∞ b p ∧
      (∀ᶠ y in 𝓝 p,a y+f (y,a y)=0 ∧ b y-f (y,b y)=0) := by
  let A := fun x:Y×ℝ=>x.2+f x
  let B := fun x:Y×ℝ=>x.2-f x
  have cS : ContDiffAt ℝ ∞ (fun x:Y×ℝ=>x.2) (p,0) := contDiff_snd.contDiffAt
  have d := (C.differentiableAt (by simp : (∞:ℕ∞ω)≠0)).hasFDerivAt
  have dS := (ContinuousLinearMap.snd ℝ Y ℝ).hasFDerivAt (x:=(p,0))
  have eqA : fderiv ℝ A (p,0) (0,1)=1+fderiv ℝ f (p,0) (0,1) := by
    have W : HasFDerivAt A _ (p,0) := dS.add d
    rw [W.fderiv]
    rfl
  have eqB : fderiv ℝ B (p,0) (0,1)=1-fderiv ℝ f (p,0) (0,1) := by
    have W : HasFDerivAt B _ (p,0) := dS.sub d
    rw [W.fderiv]
    rfl
  obtain ⟨a,a0,ac,ah⟩ := original_axis_zero_is_produced_implicitly A p 0
    (by simp [A,f0]) (cS.add C) (by rw [eqA]; exact (by linarith [(abs_lt.mp sp).1] : 0<1+fderiv ℝ f (p,0) (0,1)).ne')
  obtain ⟨b,b0,bc,bh⟩ := original_axis_zero_is_produced_implicitly B p 0
    (by simp [B,f0]) (cS.sub C) (by rw [eqB]; exact (by linarith [(abs_lt.mp sp).2] : 0<1-fderiv ℝ f (p,0) (0,1)).ne')
  exact ⟨a,b,a0,b0,ac,bc,ah.and bh⟩

theorem original_spacelike_cut_same_visible_quadrant_over_maximum
    (f:ℝ→ℝ) (lo hi a b t:ℝ) (cts:ContinuousOn f (Icc lo hi))
    (actual:∀ z∈interior (Icc lo hi),∃ d,HasDerivAt f d z ∧ |d|<1)
    (ha:a∈Icc lo hi) (hb:b∈Icc lo hi) (ht:t∈Icc lo hi)
    (A:a+f a=0) (B:b-f b=0) :
    (0<t+f t ∧ 0<t-f t ↔ max a b<t) ∧
      (0≤t+f t ∧ 0≤t-f t ↔ max a b≤t) := by
  have cA : ContinuousOn (fun z=>z+f z) (Icc lo hi) := continuousOn_id.add cts
  have cB : ContinuousOn (fun z=>z-f z) (Icc lo hi) := continuousOn_id.sub cts
  have mA := strictMonoOn_of_deriv_pos (convex_Icc lo hi) cA (fun z hz=>by
    obtain ⟨d,H,q⟩ := actual z hz
    have T : HasDerivAt (fun w:ℝ=>w+f w) (1+d) z := (hasDerivAt_id z).add H
    rw [T.deriv]
    linarith [(abs_lt.mp q).1])
  have mB := strictMonoOn_of_deriv_pos (convex_Icc lo hi) cB (fun z hz=>by
    obtain ⟨d,H,q⟩ := actual z hz
    have T : HasDerivAt (fun w:ℝ=>w-f w) (1-d) z := (hasDerivAt_id z).sub H
    rw [T.deriv]
    linarith [(abs_lt.mp q).2])
  rw [max_lt_iff,max_le_iff]
  constructor
  · constructor
    · rintro ⟨p,q⟩
      exact ⟨(mA.lt_iff_lt ha ht).mp (A ▸ p),(mB.lt_iff_lt hb ht).mp (B ▸ q)⟩
    · rintro ⟨p,q⟩
      exact ⟨A ▸ (mA ha ht p),B ▸ (mB hb ht q)⟩
  · constructor
    · rintro ⟨p,q⟩
      exact ⟨(mA.le_iff_le ha ht).mp (A ▸ p),(mB.le_iff_le hb ht).mp (B ▸ q)⟩
    · rintro ⟨p,q⟩
      exact ⟨A ▸ (mA.monotoneOn ha ht p),B ▸ (mB.monotoneOn hb ht q)⟩

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.original_axis_zero_is_produced_implicitly
#print axioms EMClassification.WedgeEdge.original_spacelike_cut_builds_two_smooth_axis_levels
#print axioms EMClassification.WedgeEdge.original_spacelike_cut_same_visible_quadrant_over_maximum
