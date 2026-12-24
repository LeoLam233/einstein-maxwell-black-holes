import C30RTod5TheSameChosenOldPhysicalCofinalHeightsHaveTheirActualHarmonicFarAnnulusBoundInTheirUnchangedNormalization
import C30RTod5TheActualMatchedRimPacketsGiveTheWholeCofinalFillingAtlasTogetherWithTheExactPhysicalCappingAndSwitchScales
import integration_tod3.RestActualGraphWrittenHeight

namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S I : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M := M) (S := S)} {τ : ℝ}
  [Finite I] {Y : I → Type*} [∀ i, TopologicalSpace (Y i)]
local notation "Q" => C30RBase H
local notation "Idx" => Option I
local notation "Ω" => (ℝ×ℝ)

/-- The single cofinal old height inherits the fixed bound on its whole
actual far end, not only on one comparison sphere. The point belongs to
the original late cuts and to their moving unmodified harmonic annuli.
The same ADM height therefore has the linear small-height estimate
after the physical large-radius scaling; no derivative estimate is used. -/
theorem c30rTod5_the_same_uncut_old_cofinal_limit_is_bounded_in_its_own_harmonic_cartesian_chart_and_linearly_small_after_true_outer_rescaling
    (N : RestActualOriginalPhysicalEndReceipt H τ)
    (Book : ActualGraphNativeLogClockCollars Q Idx)
    (B : letI := H.actualOrbitChartedSpace; C30RTod5ActualSharpFillingRimAtlas («Q» := Q) Y)
    (a : Idx → ℝ) (L : (ℝ×Ω) ≃L[ℝ] SpaceModel) (m : ℕ)
    (domains : C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales Book B a L)
    (k : OpenPartialHomeomorph Q SpaceModel) (eAF : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (R B₀ : ℝ) (KT : k.target = {x : SpaceModel | R < ‖x‖})
    (Et : eAF.source = {q : Q | q∈k.source ∧ B₀<‖k q‖})
    (sameAF : letI := H.actualOrbitChartedSpace; (B.log none).source = eAF.source)
    (f : ℕ → Q → ℝ) (j : ℕ → ℕ) (js : StrictMono j) (u : Q → ℝ)
    (limit : ∀ q, Tendsto (fun n => f (j n) q) atTop (𝓝 (u q))) :
    letI := H.actualOrbitChartedSpace
    let b (n : ℕ) (i : Idx) : ℝ := max (Book.start i) (max (B.base i) (a i))+(n:ℝ)+1
    let c (n : ℕ) (i : Idx) : ℝ := b n i+1+Real.log 8+1
    let K (n : ℕ) : Set Q := c30rTod5SameOriginalCut B.log (c (n+m))
    (∃ r₀ H₀ : ℝ, 1<r₀ ∧ 0≤H₀ ∧
      ∀ᶠ n in atTop, ∀ q∈K n, q∈(B.log none).source →
        ‖k q‖∈Ioo r₀ (2*c30rTod5OriginalRatioScale true (c (n+m) none)) → |f n q|≤H₀) →
    ∃ T≥0, ∃ H₀≥0,
      (∀ q∈k.source, T<‖k q‖ → |u q|≤H₀) ∧
      (∀ x : SpaceModel, T<‖x‖ → |restMassActualOriginalGraphHarmonicHeight H τ N k u x|≤N.a*H₀) ∧
      ∀ (r : ℝ), 0<r → ∀ x : SpaceModel, T<r*‖x‖ →
        |r⁻¹*restMassActualOriginalGraphHarmonicHeight H τ N k u (r • x)|≤N.a*H₀/r := by
  letI := H.actualOrbitChartedSpace
  letI : Fintype Idx := Fintype.ofFinite Idx
  intro b c K bound
  obtain ⟨r₀,H₀,r₀p,Hpos,hf⟩ := bound
  let T := max R (max B₀ r₀)
  have RT : R≤T := le_max_left _ _
  have rT : r₀≤T := (le_max_right _ _).trans (le_max_right _ _)
  have BT : B₀≤T := (le_max_left _ _).trans (le_max_right _ _)
  have crow (q : Q) : ∀ᶠ n : ℕ in atTop, q∈K n := by
    have A := domains.2 ({q} : Set Q) isCompact_singleton
    have A' : ∀ᶠ n : ℕ in atTop, ∃ V : Set Q, IsOpen V ∧ ({q} : Set Q)⊆V ∧ V⊆K n ∧
        ∀ p∈V, ∀ i, p∈(B.log i).source → (B.log i p).1<b (n+m) i :=
      (tendsto_add_atTop_nat m).eventually A
    exact A'.mono (fun _ ⟨V,_,qV,VK,_⟩ => VK (qV (mem_singleton q)))
  have deep (A : ℝ) (i : Idx) : ∀ᶠ n : ℕ in atTop, A<c (n+m) i := by
    let D := max (Book.start i) (max (B.base i) (a i))
    obtain ⟨b₀,hb⟩ := exists_nat_gt (A-D)
    filter_upwards [eventually_ge_atTop b₀] with n hn
    have nb : (b₀:ℝ)≤((n+m:ℕ):ℝ) := Nat.cast_le.mpr (hn.trans (Nat.le_add_right n m))
    have l : 0≤Real.log 8 := Real.log_nonneg (by norm_num)
    change A<D+((n+m:ℕ):ℝ)+1+1+Real.log 8+1
    linarith only [hb,nb,l]
  have once (q : Q) (qs : q∈k.source) (rq : T<‖k q‖) : |u q|≤H₀ := by
    have af : q∈(B.log none).source := by
      rw [sameAF, Et]
      exact ⟨qs,BT.trans_lt rq⟩
    have upper : ∀ᶠ n : ℕ in atTop, ‖k q‖<2*c30rTod5OriginalRatioScale true (c (n+m) none) := by
      let l := 3*(‖k q‖+1)
      have lp : 0<l := by dsimp [l]; positivity
      filter_upwards [deep (Real.log l) none] with n hn
      have ex := Real.exp_lt_exp.mpr hn
      rw [Real.exp_log lp] at ex
      change ‖k q‖ < 2*(Real.exp (c (n+m) none)/3)
      dsimp [l] at ex
      linarith only [ex,norm_nonneg (k q),Real.exp_pos (c (n+m) none)]
    have fit : ∀ᶠ n : ℕ in atTop, |f n q|≤H₀ := by
      filter_upwards [hf, crow q, upper] with n hn qK qu
      exact hn q qK af ⟨rT.trans_lt rq,qu⟩
    exact le_of_tendsto ((limit q).abs) (js.tendsto_atTop.eventually fit)
  have cost (x : SpaceModel) (hx : T<‖x‖) : |restMassActualOriginalGraphHarmonicHeight H τ N k u x|≤N.a*H₀ := by
    have xt : x∈k.target := by rw [KT]; exact RT.trans_lt hx
    have q := once (k.symm x) (k.map_target xt) (by simpa only [k.right_inv xt] using hx)
    unfold restMassActualOriginalGraphHarmonicHeight
    rw [abs_mul,abs_of_pos N.a0]
    exact mul_le_mul_of_nonneg_left q N.a0.le
  refine ⟨T,(zero_le_one.trans r₀p.le).trans rT,H₀,Hpos,once,cost,?_⟩
  intro r rp x hx
  have hx' : T<‖r • x‖ := by rwa [norm_smul,Real.norm_of_nonneg rp.le]
  rw [abs_mul,abs_of_pos (inv_pos.mpr rp), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (cost _ hx') (inv_nonneg.mpr rp.le)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_uncut_old_cofinal_limit_is_bounded_in_its_own_harmonic_cartesian_chart_and_linearly_small_after_true_outer_rescaling
