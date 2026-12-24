import TOD6_HORIZON_GENERATOR_ACTUAL_SLICE_ODE_DEADLINE_LOCAL_EXTENSIONS
import TOD6_HORIZON_GENERATOR_ACTUAL_CONTINUOUS_CLAMP_GERM
import TOD6_HORIZON_GENERATOR_ACTUAL_INFINITE_BRANCH_SCREEN_INTEGRAL_R4
import TOD6_HORIZON_GENERATOR_ACTUAL_INFINITE_BRANCH_CONTACT_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification

/-- Infinite-affine end, after the actual preimage of S₀ is equipped
    with the same slice vector field. A finite affine deadline is
    chosen before continuation and forces contact with the forbidden
    screen-zero ray. -/
theorem horizon_actual_infinite_height_graph_contradiction
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (V : (ℝ × B) × ℝ → (ℝ × B) × ℝ) (S : Set ((ℝ × B) × ℝ))
    (p : (ℝ × B) × ℝ) (hp : p ∈ S) (e : B)
    (m C a t₀ : ℝ) (ha : a < t₀) (hC : 0 < C) (hm : 0 ≤ m)
    (hM : p.1.2 = m • e)
    (hV : ∀ q ∈ S, ∃ U ∈ 𝓝 q, ∃ W : ((ℝ × B) × ℝ) → ((ℝ × B) × ℝ),
      ContDiffAt ℝ 1 W q ∧ EqOn W V (S ∩ U))
    (hRead : ∀ q ∈ S, 0 < q.2 ∧ q.1.2 ≠ 0 ∧
      (V q).1.2 = (-q.2) • e ∧ -C*q.2^2 ≤ (V q).2)
    (hSeed : ∃ b > t₀, ∃ f : ℝ → (ℝ × B) × ℝ, f t₀ = p ∧
      MapsTo f (Ioo a b) S ∧ ∀ t ∈ Ioo a b, HasDerivAt f (V (f t)) t)
    (hContinue : ∀ b > t₀, ∀ f : ℝ → (ℝ × B) × ℝ, f t₀ = p →
      MapsTo f (Ioo a b) S → (∀ t ∈ Ioo a b, HasDerivAt f (V (f t)) t) →
      ∃ c > b, ∃ g : ℝ → (ℝ × B) × ℝ, g t₀ = p ∧ MapsTo g (Ioo a c) S ∧
        ∀ t ∈ Ioo a c, HasDerivAt g (V (g t)) t) :
    False := by
  obtain ⟨d,hd,hContact⟩ :=
    horizon_actual_infinite_branch_hit_before_deadline e t₀ C p.2 m hC (hRead p hp).1 hm
  obtain ⟨b,hb,f,hf₀,hIn,hD⟩ := horizon_actual_slice_ode_reaches_finite_deadline_with_local_extensions V S p ha hd.le
    hV hSeed (fun t ht => hContinue t ht.1)
  let u := fun t => (f t).2
  let β := fun t => (f t).1.2
  let du := fun t => (V (f t)).2
  let I := Icc ((a+t₀)/2) ((d+b)/2)
  have hI : I ⊆ Ioo a b := by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hInner : ∀ t ∈ Icc t₀ d, t ∈ Ioo ((a+t₀)/2) ((d+b)/2) :=
    fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hReadU (t : ℝ) (ht : t ∈ I) : HasDerivAt u (du t) t :=
    (hD t (hI ht)).snd
  obtain ⟨U,hUC,huEq,huEv⟩ := horizon_actually_same_germ_continuous_clamp u
    (by linarith : (a+t₀)/2 ≤ (d+b)/2) (fun t ht => (hReadU t ht).continuousAt.continuousWithinAt)
  have hUV (t : ℝ) (ht : t ∈ Icc t₀ d) : U t = u t := huEq (Ioo_subset_Icc_self (hInner t ht))
  have hDom : Icc t₀ d ⊆ Ioo a b := fun t ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have hEq₀ : U t₀ = p.2 := (hUV t₀ ⟨le_rfl,hd.le⟩).trans (congrArg (fun q => q.2) hf₀)
  have hβ₀ : β t₀ = m • e := (congrArg (fun q => q.1.2) hf₀).trans hM
  have hβC : ContinuousOn β (Icc t₀ d) :=
    (fun t ht => ((continuous_snd.comp continuous_fst).continuousAt.comp (hD t (hDom ht)).continuousAt).continuousWithinAt)
  have hβD (t : ℝ) (ht : t ∈ Ico t₀ d) : HasDerivAt β ((-U t) • e) t := by
    have ht' : t ∈ Icc t₀ d := ⟨ht.1,ht.2.le⟩
    rw [hUV t ht', ← (hRead (f t) (hIn (hDom ht'))).2.2.1]
    exact (hD t (hDom ht')).fst.snd
  have hIntegral := horizon_actual_infinite_branch_screen_integral e t₀ d m hd.le U hUC β hβC hβ₀ hβD
  obtain ⟨t,ht,ht₀⟩ := hContact U du β hEq₀ hUC
    (fun t ht => by rw [hUV t ht]; exact (hRead (f t) (hIn (hDom ht))).1)
    (fun t ht => (hReadU t (Ioo_subset_Icc_self (hInner t ht))).congr_of_eventuallyEq (huEv t (hInner t ht)))
    (fun t ht => by rw [hUV t (Ioo_subset_Icc_self ht)]; exact (hRead (f t) (hIn (hDom (Ioo_subset_Icc_self ht)))).2.2.2)
    hIntegral
  exact (hRead (f t) (hIn (hDom ht))).2.1 ht₀

end EMClassification
#print axioms EMClassification.horizon_actual_infinite_height_graph_contradiction