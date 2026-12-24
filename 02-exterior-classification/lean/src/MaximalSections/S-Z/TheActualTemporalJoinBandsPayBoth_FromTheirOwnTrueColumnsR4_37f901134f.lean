import C30RTod5TheOriginalCarriedAndJoinedTemporalNormalsMakeOneSmoothPhysicalFutureColumnR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.SwitchedFlux Tod3.StationaryRicci
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- Wherever the actual affine clock is temporal, its true
metric-dual vector orients both real timelike columns with positive
time rate. This tests the whole future cone against the original
chart orientation, not against a possibly spacelike Killing line. -/
theorem c30rTod5_on_an_actual_temporal_band_positive_clock_velocities_share_the_same_future_orientation
    (G : Cov2) (z U V : SpaceTimeModel)
    (D : IsUnit (G z).det) (S : (G z).transpose=G z)
    (L : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (f : ∀ a b,chartB G z a b=graphMinkowskiPair (L a) (L b))
    (clock : ((G z)⁻¹) 0 0<0)
    (tU : 0<U 0) (tV : 0<V 0)
    (u : chartB G z U U<0) (v : chartB G z V V<0) : chartB G z U V<0 := by
  let W := actualAxisRepack.symm ((1:ℝ),c30rTod5ActualUnitTimeSpatialColumn (G z))
  have R : ∀ a,chartB G z a W=a 0/((G z)⁻¹) 0 0 :=
    c30rTod5_actual_unit_time_column_pairs_as_the_original_clock_not_as_the_Killing_vector G z D clock.ne
  have one : W 0=1 :=
    (c30rLead14_actualAxisRepack_symm_reads_all_slots ((1:ℝ),c30rTod5ActualUnitTimeSpatialColumn (G z))).1
  have w : chartB G z W W<0 := by rw [R,one]; exact div_neg_of_pos_of_neg zero_lt_one clock
  have uw : chartB G z U W<0 := by rw [R]; exact div_neg_of_pos_of_neg tU clock
  have vw : chartB G z V W<0 := by rw [R]; exact div_neg_of_pos_of_neg tV clock
  rw [f] at u v w uw vw ⊢
  exact c30rTod5_written_genuine_same_future_pair_has_negative_contraction _ _ _ u v w uw vw

/-- On the actual finite band the true co-rotating time-one column
may be perturbed in either radial direction, with a single strictly
positive speed read from the whole compact material band. The three
rates are tested on the same original cutoff metric and the same
physical radial differential; no smaller/stronger model metric or
second time coordinate enters the two-way communication. -/
theorem c30rTod5_one_actual_compact_temporal_band_gives_both_signed_real_future_radial_velocities
    {C : Type*} [TopologicalSpace C]
    (K : Set C) (Kc : IsCompact K) (Kn : K.Nonempty)
    (G : C→Cov2) (z W R : C→SpaceTimeModel)
    (a : ∀ x∈K,IsUnit (G x (z x)).det ∧ (G x (z x)).transpose=G x (z x) ∧
      ∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ u v,chartB (G x) (z x) u v=graphMinkowskiPair (L u) (L v))
    (clock : ∀ x∈K,((G x (z x))⁻¹) 0 0<0)
    (t : ∀ x∈K,W x 0=1 ∧ R x 0=0)
    (q₀ : ∀ x∈K,chartB (G x) (z x) (W x) (W x)<0)
    (c₀ : ContinuousOn (fun x=>chartB (G x) (z x) (W x) (W x)) K)
    (c₁ : ContinuousOn (fun x=>chartB (G x) (z x) (W x) (R x)) K)
    (c₂ : ContinuousOn (fun x=>chartB (G x) (z x) (R x) (R x)) K) :
    ∃ ε>0,∀ x∈K,∀ h : ℝ,|h|≤ε→
      let V := W x+h • R x
      chartB (G x) (z x) V V<0 ∧ V 0=1 ∧
        ∀ U : SpaceTimeModel,0<U 0→chartB (G x) (z x) U U<0→chartB (G x) (z x) V U<0 := by
  let q (x : C) := chartB (G x) (z x) (W x) (W x)
  let b (x : C) := chartB (G x) (z x) (W x) (R x)
  let c (x : C) := chartB (G x) (z x) (R x) (R x)
  obtain ⟨x₀,X₀,E₀⟩ := Kc.exists_isMaxOn Kn c₀
  obtain ⟨x₁,_,E₁⟩ := Kc.exists_isMaxOn Kn c₁.abs
  obtain ⟨x₂,_,E₂⟩ := Kc.exists_isMaxOn Kn c₂.abs
  let d := -q x₀
  let M := 1+2* |b x₁|+|c x₂|
  have d₀ : 0<d := neg_pos.mpr (q₀ x₀ X₀)
  have m₀ : 0<M := by dsimp only [M]; linarith only [abs_nonneg (b x₁),abs_nonneg (c x₂)]
  let e := min (1:ℝ) (d/(2*M))
  refine ⟨e,lt_min zero_lt_one (div_pos d₀ (mul_pos (by norm_num) m₀)),?_⟩
  intro x X h H V
  obtain ⟨D,S,L,f⟩ := a x X
  obtain ⟨tw,tr⟩ := t x X
  have sym : chartB (G x) (z x) (R x) (W x)=b x :=
    c30rLead14_written_symm_of_same_matrix (G x) (z x) (R x) (W x)
      (fun i j=>(congrArg (fun Q : Matrix Ix4 Ix4 ℝ=>Q i j) S).symm)
  have Q : chartB (G x) (z x) V V=q x+2*h*b x+h^2*c x := by
    dsimp only [V]
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,sym,q,b,c]
    ring
  have T : V 0=1 := by
    change W x 0+h*R x 0=1
    rw [tw,tr,mul_zero,add_zero]
  have h₁ : |h|≤1 := H.trans (min_le_left _ _)
  have hm : |h|≤d/(2*M) := H.trans (min_le_right _ _)
  have dhalf : |h| * M≤d/2 := by
    have q : |h| * (2*M)≤d := (le_div_iff₀ (mul_pos (by norm_num) m₀)).mp hm
    linarith only [q]
  have bnd₀ : q x≤ -d := by
    have base : q x≤q x₀ := E₀ X
    simpa only [d,neg_neg] using base
  have bnd₁ : |b x|≤|b x₁| := E₁ X
  have bnd₂ : |c x|≤|c x₂| := E₂ X
  have b₀ : 2*h*b x≤2* |h| * |b x₁| := by
    have E := (le_abs_self (h*b x)).trans
      (show |h*b x|≤|h| * |b x₁| from by rw [abs_mul]; exact mul_le_mul_of_nonneg_left bnd₁ (abs_nonneg h))
    linarith only [E]
  have c₀ : h^2*c x≤|h| * |c x₂| := by
    have P : h^2≤|h| := by
      rw [←sq_abs h,pow_two]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (abs_nonneg h)
    calc
      _≤h^2* |c x| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      _≤|h| * |c x₂| := mul_le_mul P bnd₂ (abs_nonneg _) (abs_nonneg _)
  have v : chartB (G x) (z x) V V<0 := by
    rw [Q]
    have E : 2* |h| * |b x₁|+|h| * |c x₂|≤|h| * M := by
      change _≤|h| * (1+2* |b x₁|+|c x₂|)
      nlinarith only [abs_nonneg h]
    linarith only [d₀,bnd₀,b₀,c₀,E,dhalf]
  exact ⟨v,T,fun U H Q=>c30rTod5_on_an_actual_temporal_band_positive_clock_velocities_share_the_same_future_orientation
    (G x) (z x) V U D S L f (clock x X) (by rw [T]; norm_num) H v Q⟩

#print axioms c30rTod5_on_an_actual_temporal_band_positive_clock_velocities_share_the_same_future_orientation
#print axioms c30rTod5_one_actual_compact_temporal_band_gives_both_signed_real_future_radial_velocities
end
end EMClassification.Tod4
