import GEODESIC_ACTUAL_PARAMETER_JET_R3
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two moving bases may approach the same point with no bound on
their common drift relative to the size of their difference. -/
theorem strict_secant_tendsto {α : Type*} {l : Filter α} {x y : α → E} {z v : E}
    {f : E → F} {L : E →L[ℝ] F} (h : HasStrictFDerivAt f L z)
    (hx : Tendsto x l (𝓝 z)) (hy : Tendsto y l (𝓝 z)) (a : α → ℝ)
    (hv : Tendsto (fun i => a i • (x i - y i)) l (𝓝 v)) :
    Tendsto (fun i => a i • (f (x i) - f (y i))) l (𝓝 (L v)) := by
  let δ := fun i => a i • (f (x i) - f (y i) - L (x i - y i))
  have hd : Tendsto δ l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let c := ε / (‖v‖ + 1)
    have hc : 0 < c := by unfold c;positivity
    have hb : ∀ᶠ i in l, ‖a i • (x i - y i)‖ < ‖v‖ + 1 :=
      hv.norm.eventually (gt_mem_nhds (by linarith : ‖v‖ < ‖v‖ + 1))
    have hh := (hx.prodMk_nhds hy).eventually (h.isLittleO.def hc)
    filter_upwards [hh,hb] with i hi hu
    rw [dist_zero_right]
    change ‖f (x i) - f (y i) - L (x i - y i)‖ ≤ c * ‖x i - y i‖ at hi
    calc
      _ ≤ ‖a i‖ * (c * ‖x i - y i‖) := by
        unfold δ
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)
      _ = c * ‖a i • (x i - y i)‖ := by rw [norm_smul];ring
      _ < c * (‖v‖ + 1) := mul_lt_mul_of_pos_left hu hc
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have hL : Tendsto (fun i => L (a i • (x i - y i))) l (𝓝 (L v)) :=
    (L.continuous.tendsto _).comp hv
  have he := hd.add hL
  rw [zero_add] at he
  apply he.congr
  intro i
  dsimp only [δ]
  rw [smul_sub,map_smul,sub_add_cancel]

abbrev jointFilter (t : ℝ) : Filter (ℝ × ℝ) := (𝓝[>] (0:ℝ)) ×ˢ (𝓝[Icc (0:ℝ) 1] t)

/-- Joint first variation: the base slide t→t₀ is independent of the
positive variation parameter approaching zero. -/
structure JointFirst (f : ℝ → ℝ → E) (t : ℝ) (v : E) : Prop where
  base : Tendsto (fun p : ℝ × ℝ => f 0 p.2) (jointFilter t) (𝓝 (f 0 t))
  varied : Tendsto (fun p : ℝ × ℝ => f p.1 p.2) (jointFilter t) (𝓝 (f 0 t))
  secant : Tendsto (fun p : ℝ × ℝ => p.1⁻¹ • (f p.1 p.2 - f 0 p.2))
    (jointFilter t) (𝓝 v)

namespace JointFirst
variable {f g : ℝ → ℝ → E} {t : ℝ} {u v : E}

theorem of_time {q : ℝ → E} (hq : ContinuousWithinAt q (Icc (0:ℝ) 1) t) :
    JointFirst (fun _ s => q s) t 0 := by
  have h : Tendsto (fun p : ℝ × ℝ => q p.2) (jointFilter t) (𝓝 (q t)) :=
    hq.tendsto.comp tendsto_snd
  exact ⟨h,h,by simp only [sub_self,smul_zero];exact tendsto_const_nhds⟩

theorem of_param {c : ℝ → E} (hc : HasDerivAt c u 0) (t : ℝ) :
    JointFirst (fun e _ => c e) t u := by
  have h : Tendsto Prod.fst (jointFilter t) (𝓝[≠] (0:ℝ)) :=
    tendsto_fst.mono_right (nhdsWithin_mono _ (fun _ hi => ne_of_gt hi))
  refine ⟨tendsto_const_nhds,hc.continuousAt.tendsto.comp (h.mono_right nhdsWithin_le_nhds),?_⟩
  simpa only [comp_def,slope_def_module,sub_zero] using hc.tendsto_slope.comp h

theorem add (h : JointFirst f t u) (k : JointFirst g t v) :
    JointFirst (fun e s => f e s + g e s) t (u+v) := by
  refine ⟨h.base.add k.base,h.varied.add k.varied,(h.secant.add k.secant).congr ?_⟩
  intro p
  rw [← smul_add,add_sub_add_comm]

theorem smul {r : ℝ → ℝ → ℝ} {a : ℝ} (h : JointFirst r t a) (k : JointFirst f t u) :
    JointFirst (fun e s => r e s • f e s) t (r 0 t • u + a • f 0 t) := by
  refine ⟨h.base.smul k.base,h.varied.smul k.varied,
    ((h.varied.smul k.secant).add (h.secant.smul k.base)).congr ?_⟩
  intro p
  rw [smul_comm (r p.1 p.2),smul_assoc,← smul_add,smul_sub,sub_smul,sub_add_sub_cancel]

theorem prod {r : ℝ → ℝ → F} {a : F} (h : JointFirst f t u) (k : JointFirst r t a) :
    JointFirst (fun e s => (f e s,r e s)) t (u,a) :=
  ⟨h.base.prodMk_nhds k.base,h.varied.prodMk_nhds k.varied,h.secant.prodMk_nhds k.secant⟩

theorem comp (h : JointFirst f t u) {φ : E → F} {D : E →L[ℝ] F}
    (hd : HasStrictFDerivAt φ D (f 0 t)) :
    JointFirst (fun e s => φ (f e s)) t (D u) :=
  ⟨hd.continuousAt.tendsto.comp h.base,hd.continuousAt.tendsto.comp h.varied,
    strict_secant_tendsto hd h.varied h.base _ h.secant⟩

end JointFirst
end
end EMClassification
#print axioms EMClassification.strict_secant_tendsto
#print axioms EMClassification.JointFirst.of_time
#print axioms EMClassification.JointFirst.of_param
#print axioms EMClassification.JointFirst.add
#print axioms EMClassification.JointFirst.smul
#print axioms EMClassification.JointFirst.prod
#print axioms EMClassification.JointFirst.comp
