import HORIZON_RECURRENCE_OPEN_RETURNS_R3

open Set Filter Function Metric
open scoped Topology
namespace EMClassification

/-- The recurrence argument only uses diameters in one fixed chart.
This avoids metrization assumptions on the full spacetime. -/
theorem horizon_recurrence_one_chart {X E : Type*} [TopologicalSpace X] [T2Space X]
    [MetricSpace E] (G : X → X) (hG : Continuous G)
    (e : X → E) (d : E → X) {O Z : Set X}
    (ho : IsOpen O) (hZ : IsClosed ((Subtype.val : O → X) ⁻¹' Z))
    (hMeet : (O ∩ Z).Nonempty) (he : ContinuousOn e O)
    (hd : ContinuousOn d (e '' O)) (hInv : LeftInvOn d e O)
    (hshrink : ∀ U, IsOpen U → U ⊆ O → ∀ x ∈ U, ∀ ε > (0:ℝ),
      ∃ V, IsOpen V ∧ x ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
        ∀ a ∈ closure V, ∀ b ∈ closure V, dist (e a) (e b) ≤ ε)
    (hreturn : ∀ U, IsOpen U → U ⊆ O → (U ∩ Z).Nonempty → ∀ n : ℕ,
      ∃ m > n, ∃ x ∈ U ∩ Z, (G^[m]) x ∈ U) :
    ∃ x ∈ O ∩ Z, ∃ N : ℕ → ℕ, (∀ n, n < N n) ∧
      Tendsto (fun n => (G^[N n]) x) atTop (𝓝 x) := by
  classical
  let Good := fun V : Set X => IsOpen V ∧ (V ∩ Z).Nonempty ∧ IsCompact (closure V) ∧
    closure V ⊆ O
  let Next := fun (n : ℕ) (V W : Set X) (m : ℕ) =>
    closure W ⊆ V ∧ MapsTo (G^[m]) (closure W) V ∧
      ∀ a ∈ closure W, ∀ b ∈ closure W, dist (e a) (e b) ≤ (1:ℝ)/(n+2)
  obtain ⟨x,hxO,hxZ⟩ := hMeet
  obtain ⟨V₀,ho₀,hx₀,hK₀,hKO₀,hdiam₀⟩ :=
    hshrink O ho (Subset.refl _) x hxO 1 zero_lt_one
  let v₀ : {V // Good V} := ⟨V₀,ho₀,⟨x,hx₀,hxZ⟩,hK₀,hKO₀⟩
  have step (n : ℕ) (V : {V // Good V}) :
      ∃ m > n, ∃ W : {V // Good V}, Next n V.val W.val m := by
    have hVO : V.val ⊆ O := subset_closure.trans V.property.2.2.2
    obtain ⟨m,hm,z,hz,hGz⟩ := hreturn _ V.property.1 hVO V.property.2.1 n
    let U := V.val ∩ (G^[m]) ⁻¹' V.val
    have hU : IsOpen U := V.property.1.inter (V.property.1.preimage (hG.iterate m))
    obtain ⟨W,hW,hzW,hCW,hWC,hdiam⟩ :=
      hshrink U hU (inter_subset_left.trans hVO) z ⟨hz.1,hGz⟩ ((1:ℝ)/(n+2)) (by positivity)
    exact ⟨m,hm,⟨W,hW,⟨z,hzW,hz.2⟩,hCW,hWC.trans (inter_subset_left.trans hVO)⟩,
      fun _ ha => (hWC ha).1,fun _ ha => (hWC ha).2,hdiam⟩
  choose Nstep hNstep Wstep hWstep using step
  let V : ℕ → {V // Good V} := Nat.rec v₀ Wstep
  let N := fun n => Nstep n (V n)
  let K := fun n => closure (V n).val
  have hKO (n : ℕ) : K n ⊆ O := (V n).property.2.2.2
  have hKstep (n : ℕ) : K (n+1) ⊆ K n :=
    fun _ h => subset_closure ((hWstep n (V n)).1 h)
  have hKm : Antitone K := antitone_nat_of_succ_le hKstep
  have hPair (n : ℕ) : (K n ∩ Z).Nonempty :=
    (V n).property.2.1.mono (fun _ h => ⟨subset_closure h.1,h.2⟩)
  have hKd (n : ℕ) : ∀ a ∈ K n, ∀ b ∈ K n, dist (e a) (e b) ≤ (1:ℝ)/(n+1) := by
    cases n with
    | zero => simpa [K,V,v₀] using hdiam₀
    | succ n => simpa only [Nat.cast_succ,add_assoc,one_add_one_eq_two] using (hWstep n (V n)).2.2
  have hKr (n : ℕ) : MapsTo (G^[N n]) (K (n+1)) (K n) :=
    fun _ h => subset_closure ((hWstep n (V n)).2.1 h)
  choose z hz using hPair
  let D := e '' K 0
  have hD : IsCompact D := hK₀.image_of_continuousOn (he.mono (hKO 0))
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let u : ℕ → D := fun n => ⟨e (z n),mem_image_of_mem _ (hKm (Nat.zero_le n) (hz n).1)⟩
  obtain ⟨a,σ,hσ,hu⟩ := CompactSpace.tendsto_subseq u
  have hEsc : Tendsto (fun n => e (z (σ n))) atTop (𝓝 a.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hu
  obtain ⟨q,hqK,haq⟩ := a.property
  rw [← haq] at hEsc
  have hqO := hKO 0 hqK
  have hDq : d (e q) = q := hInv hqO
  have hzO (n : ℕ) : z n ∈ O := hKO n (hz n).1
  have hT : Tendsto (fun n => z (σ n)) atTop (𝓝 q) := by
    have heT : Tendsto (fun n => e (z (σ n))) atTop (𝓝[e '' O] (e q)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hEsc,Eventually.of_forall (fun n => mem_image_of_mem _ (hzO (σ n)))⟩
    have hI (n : ℕ) : d (e (z (σ n))) = z (σ n) := hInv (hzO _)
    have hT' := (hd (e q) (mem_image_of_mem _ hqO)).tendsto.comp heT
    change Tendsto (fun n => d (e (z (σ n)))) atTop (𝓝 (d (e q))) at hT'
    simpa only [hDq,hI] using hT' 
  have hqZ : q ∈ Z := by
    have ht : Tendsto (fun n => (⟨z (σ n),hzO (σ n)⟩ : O)) atTop (𝓝 ⟨q,hqO⟩) :=
      tendsto_subtype_rng.mpr hT
    exact hZ.mem_of_tendsto ht (Eventually.of_forall (fun n => (hz (σ n)).2))
  have hqAll (n : ℕ) : q ∈ K n := by
    apply isClosed_closure.mem_of_tendsto hT
    filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop n)] with k hk
    exact hKm hk (hz (σ k)).1
  have hRetO (n : ℕ) : (G^[N n]) q ∈ O := hKO _ (hKr n (hqAll (n+1)))
  have hRetE : Tendsto (fun n => e ((G^[N n]) q)) atTop (𝓝 (e q)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
    refine ⟨m,fun n hn => lt_of_le_of_lt (hKd n _ (hKr n (hqAll (n+1))) _ (hqAll _)) ?_⟩
    have hb : (m:ℝ) ≤ n := by exact_mod_cast hn
    have hlt : 1 < (m:ℝ)*ε := (div_lt_iff₀ hε).mp hm
    rw [div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    nlinarith only [hlt,mul_nonneg hε.le (show 0 ≤ (n:ℝ)+1-m by linarith only [hb])]
  have hRetE' : Tendsto (fun n => e ((G^[N n]) q)) atTop (𝓝[e '' O] (e q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hRetE,Eventually.of_forall (fun n => mem_image_of_mem _ (hRetO n))⟩
  have hRet := (hd (e q) (mem_image_of_mem _ hqO)).tendsto.comp hRetE'
  refine ⟨q,⟨hqO,hqZ⟩,N,fun n => hNstep n (V n),?_⟩
  have hI (n : ℕ) : d (e ((G^[N n]) q)) = (G^[N n]) q := hInv (hRetO n)
  change Tendsto (fun n => d (e ((G^[N n]) q))) atTop (𝓝 (d (e q))) at hRet
  simpa only [hDq,hI] using hRet

end EMClassification
#print axioms EMClassification.horizon_recurrence_one_chart
