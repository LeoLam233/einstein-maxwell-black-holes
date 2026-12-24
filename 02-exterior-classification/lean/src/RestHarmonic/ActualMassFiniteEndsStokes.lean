import integration_tod3.RestActualMassDisjointEndCutoffs
import integration_tod3.RestActualMassInnerCollarLimit

/-! The physical finite-end Stokes integration. One cutoff is
the selected outer end; its value is the exact same flux, while
every other cutoff represents an individual physical inner
collar whose contribution vanishes. The global test, not an
added integrability hypothesis, produces the energy integral. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false

theorem rest_mass_finite_product_cover_from_actual_end_cutoffs
    {X I : Type*} (u : ℕ→I→X→ℝ) (s : Finset I)
    (upper : ∀ n i x,u n i x≤1)
    (mono : ∀ i j,i≤j→∀ k x,u i k x≤u j k x)
    (cover : ∀ i∈s,∀ x,∃ n,u n i x=1) :
    ∀ x,∃ n,(∏ i∈s,u n i x)=1 := by
  classical
  intro x
  have E (t : Finset I) (h : t⊆s) : ∃ n,∀ i∈t,u n i x=1 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert i t ni ih =>
      obtain ⟨n,Hn⟩ := ih (fun j hj=>h (Finset.mem_insert_of_mem hj))
      obtain ⟨m,Hm⟩ := cover i (h (Finset.mem_insert_self i t)) x
      refine ⟨max n m,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with hj|hj
      · subst j
        have M := mono m (max n m) (le_max_right _ _) i x
        rw [Hm] at M
        exact le_antisymm (upper _ _ _) M
      · have M := mono n (max n m) (le_max_left _ _) j x
        rw [Hn j hj] at M
        exact le_antisymm (upper _ _ _) M
  obtain ⟨n,D⟩ := E s (fun _ hi=>hi)
  refine ⟨n,?_⟩
  rw [Finset.prod_congr rfl D,Finset.prod_const_one]

theorem rest_mass_actual_finite_ends_full_energy_from_true_cutoff_stokes
    {M I : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [SecondCountableTopology M] [T2Space M] [NormalSpace M]
    [SigmaCompactSpace M] [LocallyCompactSpace M] [ChartedSpace SpaceModel M]
    [IsManifold CutModel ∞ M] {A : ActualSpatialMetricAtlas M}
    (W : RestActualSpatialDivergenceField A) (E0 : ∀ x,0≤W.divergence x)
    (compatible : ∀ v : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ v → restActualSpatialWrittenSmooth A v)
    (s : Finset I) (out : I) (oS : out∈s) (u : ℕ→I→M→ℝ) (C : ℕ→I→Set M)
    (closed : ∀ n i,i∈s→IsClosed (C n i))
    (disj : ∀ n i,i∈s→∀ j∈s,i≠j→Disjoint (C n i) (C n j))
    (outside : ∀ n i,i∈s→∀ y∉C n i,u n i y=1)
    (u0 : ∀ n i x,0≤u n i x) (u1 : ∀ n i x,u n i x≤1)
    (mono : ∀ i j,i≤j→∀ k x,u i k x≤u j k x)
    (cover : ∀ i∈s,∀ x,∃ n,u n i x=1)
    (smooth : ∀ n,restActualSpatialWrittenSmooth A (fun x=>∏ i∈s,u n i x))
    (compact : ∀ n,HasCompactSupport (fun x=>∏ i∈s,u n i x))
    (pairs : ∀ n i,i∈s→Integrable (W.pairing (u n i)) A.volume)
    (f : ℕ→ℝ) (m : ℝ) (outRead : ∀ n,(∫ x,W.pairing (u n out) x ∂A.volume)= -f n)
    (outLimit : Tendsto f atTop (𝓝 m))
    (innerLimit : ∀ i∈s,i≠out→Tendsto (fun n=>∫ x,W.pairing (u n i) x ∂A.volume) atTop (𝓝 0)) :
    Integrable W.divergence A.volume ∧ (∫ x,W.divergence x ∂A.volume)=m := by
  classical
  let c := fun n x=>∏ i∈s,u n i x
  have p0 (n : ℕ) (x : M) : 0≤c n x := Finset.prod_nonneg (fun i _=>u0 n i x)
  have p1 (n : ℕ) (x : M) : c n x≤1 := by
    unfold c
    have B (t : Finset I) : (∏ k∈t,u n k x)≤1 := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t ni ih =>
        rw [Finset.prod_insert ni]
        exact (mul_le_mul_of_nonneg_right (u1 n i x) (Finset.prod_nonneg
          (fun k _=>u0 n k x))).trans (by rwa [one_mul])
    exact B s
  have pm (i j : ℕ) (ij : i≤j) (x : M) : c i x≤c j x := by
    unfold c
    have B (t : Finset I) : (∏ k∈t,u i k x)≤∏ k∈t,u j k x := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert k t nk ih =>
        simp only [Finset.prod_insert nk]
        exact mul_le_mul (mono i j ij k x) ih (Finset.prod_nonneg (fun u' _=>u0 i u' x)) (u0 j k x)
    exact B s
  have pc : ∀ x,∃ n,c n x=1 := rest_mass_finite_product_cover_from_actual_end_cutoffs u s u1 mono cover
  have H (n : ℕ) := W.native_global_compact_separate_pairings compatible (c n) (smooth n) (compact n)
  let G := fun n i=>∫ x,W.pairing (u n i) x ∂A.volume
  let R := fun n=>∑ i∈s.erase out,G n i
  have rlim : Tendsto R atTop (𝓝 0) := by
    have Z := tendsto_finsetSum (s.erase out) (fun i hi=>
      innerLimit i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1)
    simpa only [Finset.sum_const_zero] using Z
  have E (n : ℕ) : (∫ x,c n x*W.divergence x ∂A.volume)=f n-R n := by
    have J : W.pairing (c n)=(fun x=>∑ i∈s,W.pairing (u n i) x) :=
      funext (W.pairing_product_of_disjoint_end_cuts (u n) s (C n) (closed n) (disj n) (outside n))
    rw [(H n).2,J,integral_finsetSum s (pairs n)]
    change -(∑ i∈s,G n i)=f n-R n
    rw [←Finset.insert_erase oS,Finset.sum_insert (Finset.notMem_erase out s)]
    change -(G n out+R n)=_
    rw [show G n out= -f n from outRead n]
    ring
  have L := outLimit.sub rlim
  rw [sub_zero] at L
  exact rest_mass_actual_nondecreasing_smooth_test_exhaustion A.volume c
    (fun n=>(rest_actual_native_written_smooth_is_continuous (c n) (smooth n)).measurable)
    p0 p1 pm pc W.divergence W.divContinuous.measurable E0 (fun n=>(H n).1) m
    (L.congr (fun n=>(E n).symm))

#print axioms rest_mass_finite_product_cover_from_actual_end_cutoffs
#print axioms rest_mass_actual_finite_ends_full_energy_from_true_cutoff_stokes
end
end EMClassification.Tod3.RestHarmonic
