import C30RSeatSpin.OriginalPhysicalTheSameOldADMJacobiLapseTendsToOneUniformlyOnItsOwnOriginalHarmonicTailR3
import integration_tod3.RestActualLapseStrictGlobal
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_DOC_STATIONARY_ORBIT_IS_PRECONNECTED_AND_THE_GENUINE_SIGNED_SECOND_PROJECTIVE_POTENTIAL_ESCAPES_ON_EVERY_ORIGINAL_SECTION_WITHOUT_AN_INDEPENDENT_MARKED_END_RAW_M117

/-! Apply the original Jacobi maximum principle on the same measured old
maximal graph. The uniform outer trace is produced by its own ADM
book, the two sequences use its actual outer Cartesian chart and one
of its actual inner logarithmic collars, and the compact superlevels
use only the given original counted late truncations. The true inner
old-section lapse trace remains a physical input. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Matrix Tod4 SpinClifford RestNewton Recovery ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_same_original_old_ADM_and_inner_lapse_traces_on_the_genuine_counted_collar_roster_make_its_own_measured_lapse_strictly_between_zero_and_one
    (D : RestActualOriginalPhysicalEndReceipt H τ) {u : Q→ℝ}
    {k : OpenPartialHomeomorph Q SpaceModel} (K : RestMassActualOneGraphNativeADMBook H τ D u k)
    {I : Type*} [Fintype I] {A : I→Type*} [∀i,TopologicalSpace (A i)]
    (J : ∀i,OpenPartialHomeomorph Q (ℝ×A i)) (d : I→ℝ)
    (target : ∀i,(J i).target=Ioi (d i) ×ˢ (univ : Set (A i)))
    (i₀ : I) (y₀ : A i₀) :
    let T : Option I→ℕ→Set Q := fun
      | none,j=>{q | q∈k.source ∧ Real.exp (j:ℝ)<‖k q‖}
      | some i,j=>{q | q∈(J i).source ∧ (j:ℝ)<((J i) q).1}
    (∀ᶠ j in atTop,IsCompact (⋃ i,T i j)ᶜ) →
    (∀(i:I) (ε:ℝ),0<ε→∃c:ℝ,∀q∈(J i).source,c<((J i) q).1→K.N q<ε) →
    ∀q:Q,0<K.N q ∧ K.N q<1 := by
  letI : PreconnectedSpace Q :=
    ⟨kn_actual_the_whole_original_orbit_of_the_standard_outer_communications_domain_is_preconnected_without_any_future_slice_or_choice_of_end_model H⟩
  intro T late inner
  let dim : Module.finrank ℝ SpaceTimeModel=4 := finrank_euclideanSpace_fin
  obtain ⟨Ns,_,_,_⟩ :=
    rest_mass_actual_lapse_atlas_native_Jacobi_from_original_foliation_charts K.atlas K.N K.Q K.foliation dim
  have NC := rest_mass_actual_written_lapse_continuous K.atlas K.N Ns
  obtain ⟨m,hm⟩ := eventually_atTop.1 late
  let U : Option I→ℕ→Set Q := fun i n=>T i (m+n)
  have cut (n:ℕ) : IsCompact (⋃i,U i n)ᶜ := hm (m+n) (by omega)
  have naturals (B:ℝ) : ∀ᶠ n:ℕ in atTop,B<(n:ℝ) :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop B))
  have offset (B:ℝ) : ∀ᶠ n:ℕ in atTop,B<((m+n:ℕ):ℝ) := by
    filter_upwards [naturals B] with n hn
    exact hn.trans_le (by exact_mod_cast (show n≤m+n by omega))
  have reads (i:Option I) (c:ℝ) (hc:1<c) :
      ∀ᶠ n:ℕ in atTop,∀q∈U i n,K.N q<c := by
    cases i with
    | none =>
      obtain ⟨R,R1,far⟩ := the_same_old_physical_ADM_Jacobi_lapse_has_its_uniform_unit_trace_on_the_whole_untrimmed_harmonic_tail
        D K (c-1) (sub_pos.mpr hc)
      filter_upwards [offset (Real.log R)] with n hn
      intro q hq
      change q∈k.source ∧ Real.exp ((m+n:ℕ):ℝ)<‖k q‖ at hq
      have eR : R<Real.exp ((m+n:ℕ):ℝ) := by
        have x := Real.exp_lt_exp.mpr hn
        rwa [Real.exp_log (zero_lt_one.trans_le R1)] at x
      have pay := far (k q) (eR.trans hq.2)
      rw [k.left_inv hq.1] at pay
      linarith only [(abs_lt.mp pay).2]
    | some i =>
      obtain ⟨B,hB⟩ := inner i c (zero_lt_one.trans hc)
      filter_upwards [offset B] with n hn
      intro q hq
      change q∈(J i).source ∧ ((m+n:ℕ):ℝ)<((J i) q).1 at hq
      exact hB q hq.1 (hn.trans hq.2)
  have super := rest_mass_actual_lapse_superlevels_compact_from_finitely_many_ends K.N NC U cut reads
  let out (n:ℕ) : Q := k.symm ((n:ℝ) • endUnitAxis 0)
  have Lout : Tendsto (fun n=>K.N (out n)) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.2
    intro ε ep
    obtain ⟨R,_,far⟩ := the_same_old_physical_ADM_Jacobi_lapse_has_its_uniform_unit_trace_on_the_whole_untrimmed_harmonic_tail D K ε ep
    filter_upwards [naturals R] with n hn
    have norm : ‖(n:ℝ) • endUnitAxis 0‖=(n:ℝ) := by
      rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg n),norm_original_end_axis_unit,mul_one]
    simpa only [out,Real.dist_eq] using far ((n:ℝ) • endUnitAxis 0) (norm.symm ▸ hn)
  let r (n:ℕ) := d i₀+(n:ℝ)+1
  let inn (n:ℕ) : Q := (J i₀).symm (r n,y₀)
  have rt (n:ℕ) : (r n,y₀)∈(J i₀).target := by
    rw [target i₀]
    refine ⟨?_,mem_univ _⟩
    change d i₀<d i₀+(n:ℝ)+1
    linarith only [show (0:ℝ)≤n from Nat.cast_nonneg n]
  have Lin : Tendsto (fun n=>K.N (inn n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε ep
    obtain ⟨B,hB⟩ := inner i₀ ε ep
    filter_upwards [naturals (B-d i₀-1)] with n hn
    have src : inn n∈(J i₀).source := (J i₀).map_target (rt n)
    have read : (J i₀) (inn n)=(r n,y₀) := (J i₀).right_inv (rt n)
    have br : B<((J i₀) (inn n)).1 := by
      rw [read]
      change B<d i₀+(n:ℝ)+1
      linarith
    simpa only [Real.dist_eq,sub_zero,abs_of_pos (K.Npositive (inn n))] using hB (inn n) src br
  exact rest_mass_actual_original_positive_lapse_strictly_below_one K.atlas K.N K.Q K.foliation dim super out inn Lout Lin

#print axioms the_same_original_old_ADM_and_inner_lapse_traces_on_the_genuine_counted_collar_roster_make_its_own_measured_lapse_strictly_between_zero_and_one
end
end EMClassification.Tod3.RestHarmonic
