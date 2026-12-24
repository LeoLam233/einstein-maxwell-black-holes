import TOD2_NORM_RADIAL_GRAPH_COHERENCE_R2
import TOD2_NORM_LIFT_STRIP
import TOD2_NORM_LIFT_UNIFORM_R4

/-! Uniqueness is only needed inside the physical moving strip.
The actual paths have this bound by the original amplitude bootstrap,
and rescaling preserves exactly the same radial envelope. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped Topology ContDiff NNReal
noncomputable section
set_option maxRecDepth 3550
set_option maxHeartbeats 3200000
local notation "X" => (ℝ×ℝ)

theorem true_height_path_picard (F₀ : Time×ℝ→ℝ) (h : C(Time,ℝ))
    (nonneg : ∀t,0≤h t) (cont : ContinuousOn F₀ {u| |u.2|≤h u.1})
    (P : ℝ→ℝ) (start : P 0=0)
    (valid : ∀t:Time,|P t.val|≤h t)
    (deriv : ∀t:Time,HasDerivAt P (F₀ (t,P t.val)) t.val) :
    ∃y : C(Time,ℝ), (∀t,y t=P t.val) ∧ picard (rightSideInStrip F₀ h nonneg cont) y=y := by
  let f := rightSideInStrip F₀ h nonneg cont
  have cs : ContinuousOn P (Icc (0:ℝ) 1) :=
    fun _ ht=>(deriv ⟨_,ht⟩).continuousAt.continuousWithinAt
  let y : C(Time,ℝ) := ⟨fun t=>P t.val,continuousOn_iff_continuous_domRestrict.mp cs⟩
  refine ⟨y,fun _=>rfl,?_⟩
  apply ContinuousMap.ext
  intro t
  change (∫s in (0:ℝ)..t.val,integrand f y s)=P t.val
  have Q (s : ℝ) (hs : s∈Ioo (0:ℝ) t.val) : HasDerivAt P (integrand f y s) s := by
    have m : s∈Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le.trans t.property.2⟩
    have N : ParallelIVP.clamp s=⟨s,m⟩ := by
      apply Subtype.ext
      exact congrArg Subtype.val (ParallelIVP.clamp_eq (⟨s,m⟩ : Time))
    rw [integrand,N]
    change HasDerivAt P (F₀ (⟨s,m⟩,clip (h ⟨s,m⟩) (P s))) s
    rw [clip_is_id_on_strip _ _ (valid ⟨s,m⟩)]
    exact deriv ⟨s,m⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
      (cs.mono (fun s hs=>⟨hs.1,hs.2.trans t.property.2⟩)) Q
      ((integrand_continuous f y).intervalIntegrable _ _),start,sub_zero]

theorem true_height_two_paths_inside_same_strip (F₀ : Time×ℝ→ℝ) (h L : C(Time,ℝ))
    (nonneg : ∀t,0≤h t) (nonnegL : ∀t,0≤L t)
    (cont : ContinuousOn F₀ {u| |u.2|≤h u.1})
    (small : (∫s in (0:ℝ)..1,L (ParallelIVP.clamp s))≤1/2)
    (price : ∀t:Time,∀a b:ℝ,|a|≤h t→|b|≤h t→‖F₀ (t,a)-F₀ (t,b)‖≤L t*‖a-b‖)
    (P Q : ℝ→ℝ) (p0 : P 0=0) (q0 : Q 0=0)
    (pValid : ∀t:Time,|P t.val|≤h t) (qValid : ∀t:Time,|Q t.val|≤h t)
    (pDeriv : ∀t:Time,HasDerivAt P (F₀ (t,P t.val)) t.val)
    (qDeriv : ∀t:Time,HasDerivAt Q (F₀ (t,Q t.val)) t.val) :
    ∀t:Time,P t.val=Q t.val := by
  let f := rightSideInStrip F₀ h nonneg cont
  obtain ⟨p,readp,hp⟩ := true_height_path_picard F₀ h nonneg cont P p0 pValid pDeriv
  obtain ⟨q,readq,hq⟩ := true_height_path_picard F₀ h nonneg cont Q q0 qValid qDeriv
  have FP : ∀t:Time,∀a b:ℝ,‖f (t,a)-f (t,b)‖≤L t*‖a-b‖ := by
    intro t a b
    exact (price t _ _ (clip_in_strip _ _ (nonneg t)) (clip_in_strip _ _ (nonneg t))).trans
      (mul_le_mul_of_nonneg_left (clip_real_nonexpansive (h t) a b) (nonnegL t))
  have H := (picard_contraction_integrated f L nonnegL small FP).toLipschitzWith.dist_le_mul p q
  change dist (picard (rightSideInStrip F₀ h nonneg cont) p) (picard (rightSideInStrip F₀ h nonneg cont) q)≤_ at H
  rw [hp,hq] at H
  have V : dist p q≤(1/2:ℝ)*dist p q := by exact_mod_cast H
  have E : p=q := dist_eq_zero.mp (by linarith only [V,dist_nonneg (x:=p) (y:=q)])
  intro t
  rw [←readp,←readq,E]

theorem true_rescaled_height_uses_same_envelope (Z : ℝ) (x : X) (s t : ℝ)
    (hs : 0≤s) : normLiftRadius Z (t*‖s • x‖)=normLiftRadius Z ((s*t)*‖x‖) := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
  congr 1
  ring

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.true_height_path_picard
#print axioms EMClassification.RadialLiftIVP.true_height_two_paths_inside_same_strip
#print axioms EMClassification.RadialLiftIVP.true_rescaled_height_uses_same_envelope
