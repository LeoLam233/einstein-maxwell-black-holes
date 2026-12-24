import CHRONOLOGY_LOCAL_ENDPOINT_ARITHMETIC_R2
import CAUSAL
import STATIONARY_FUTURE_CORE_R2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose

open scoped BigOperators

namespace EMClassification

noncomputable def chronologyFixedTimeVector (η : ℝ) : SpaceTimeModel :=
  EuclideanSpace.single (0 : Fin 4) η

noncomputable def chronologyFixedTimeForm (η : ℝ) : SpaceTimeModel →L[ℝ] ℝ :=
  innerSL ℝ (chronologyFixedTimeVector η)

theorem chronologyFixedTimeForm_eval (η : ℝ) (w : SpaceTimeModel) :
    chronologyFixedTimeForm η w = η*w 0 := by
  change inner ℝ (EuclideanSpace.single (0 : Fin 4) η) w = η*w 0
  simpa using EuclideanSpace.inner_single_left (0 : Fin 4) η w

theorem chronologyFixedTime_norm_eq (η : ℝ) (hη : η^2=1) :
    ‖chronologyFixedTimeVector η‖ = 1 := by
  have hh : |η| = 1 := by
    have hs : |η|^2 = 1 := (sq_abs η).trans hη
    nlinarith [abs_nonneg η]
  simpa only [chronologyFixedTimeVector, PiLp.norm_single, Real.norm_eq_abs] using hh

theorem chronologyFixedTime_spatialSquare (w : SpaceTimeModel) :
    ‖w‖^2 = (w 0)^2 + ∑ i : Fin 3, (w i.succ)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]

theorem chronologyFixedTime_normalizedSquare (η : ℝ) (hη : η^2=1)
    (w : SpaceTimeModel) (hw : chronologyFixedTimeForm η w = 1) :
    (w 0)^2 = 1 := by
  rw [chronologyFixedTimeForm_eval] at hw
  have ht := congrArg (fun t : ℝ => t^2) hw
  simp only [mul_pow, hη, one_mul, one_pow] at ht
  exact ht

end EMClassification

open scoped BigOperators

namespace EMClassification

theorem chronologyFrame_coord_le_norm (u : SpaceTimeModel) (i : Fin 4) :
    |u i| ≤ ‖u‖ := by
  have h : (u i)^2 ≤ ‖u‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
  by_contra! hn
  have hp : 0 < (|u i| - ‖u‖) * (|u i| + ‖u‖) :=
    mul_pos (sub_pos.mpr hn)
      (add_pos_of_pos_of_nonneg ((norm_nonneg u).trans_lt hn) (norm_nonneg u))
  nlinarith only [hp, h, sq_abs (u i)]

theorem chronologyFrame_bilinearExpansion (B : SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ)
    (u v : SpaceTimeModel) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    B u v = ∑ i : Fin 4, ∑ j : Fin 4, B (b i) (b j) * u i * v j := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have decomp (w : SpaceTimeModel) : (∑ i : Fin 4, w i • b i) = w := by
    simpa only [b,EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w
  change B u v = ∑ i : Fin 4, ∑ j : Fin 4, B (b i) (b j) * u i * v j
  calc
    B u v = B (∑ i : Fin 4, u i • b i) (∑ j : Fin 4, v j • b j) := by
      rw [decomp, decomp]
    _ = ∑ i : Fin 4, ∑ j : Fin 4, B (b i) (b j) * u i * v j := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ =>
        Finset.sum_congr rfl (fun j _ => by ring))

theorem chronologyFrame_actualBilinearBound (B : SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hB : ∀ i j : Fin 4, |B (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j)| ≤ δ) (u v : SpaceTimeModel) :
    |B u v| ≤ 16*δ*‖u‖*‖v‖ := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have h := chronologyCoefficientPairingBound (fun i j : Fin 4 => B (b i) (b j))
      (fun i => u i) (fun j => v j) δ ‖u‖ ‖v‖ hδ (norm_nonneg u) hB
      (chronologyFrame_coord_le_norm u) (chronologyFrame_coord_le_norm v)
  rw [chronologyFrame_bilinearExpansion B u v]
  norm_num at h
  convert h using 1
  ring

end EMClassification

open scoped BigOperators

namespace EMClassification

def chronologyFlatForm (u v : SpaceTimeModel) : ℝ :=
  -(u 0 * v 0) + ∑ i : Fin 3, u i.succ * v i.succ

theorem chronologyFlatForm_pair_time (η : ℝ) (w : SpaceTimeModel) :
    chronologyFlatForm w (chronologyFixedTimeVector η) = -chronologyFixedTimeForm η w := by
  rw [chronologyFixedTimeForm_eval]
  simp [chronologyFlatForm, chronologyFixedTimeVector,
    Fin.succ_ne_zero, mul_comm]

theorem chronologyFlatForm_choose_futureTime
    (v : SpaceTimeModel) (hv : chronologyFlatForm v v < 0) :
    ∃ η : ℝ, η^2=1 ∧ chronologyFlatForm v (chronologyFixedTimeVector η) < 0 := by
  have hv₀ : v 0 ≠ 0 := by
    intro h
    simp only [chronologyFlatForm,h,zero_mul,neg_zero,zero_add] at hv
    exact (not_lt_of_ge (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i.succ))) hv
  by_cases hp : 0 < v 0
  · refine ⟨1, by norm_num, ?_⟩
    rw [chronologyFlatForm_pair_time, chronologyFixedTimeForm_eval, one_mul]
    exact neg_neg_of_pos hp
  · have hn := lt_of_le_of_ne (le_of_not_gt hp) hv₀
    refine ⟨-1, by norm_num, ?_⟩
    rw [chronologyFlatForm_pair_time, chronologyFixedTimeForm_eval, neg_one_mul, neg_neg]
    exact hn

/-- Uniform estimates on the future-normalized cone, on the same written
chart. This is also the estimate used at the *shifted* base point for the
mixed pairing, where w need not remain causal for the changed metric. -/
theorem chronologyNearFrame_normalized_square_and_pair
    (B : SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ)
    (η : ℝ) (hη : η^2=1)
    (hB : ∀ u v, |B u v-chronologyFlatForm u v| ≤ (1/4)*‖u‖*‖v‖)
    (w : SpaceTimeModel) (hτ : chronologyFixedTimeForm η w = 1)
    (hw : B w w ≤ 0) :
    ‖w‖^2 ≤ 3 ∧ B w (chronologyFixedTimeVector η) ≤ -(1/2) := by
  let S := ∑ i : Fin 3, (w i.succ)^2
  have hw₀ := chronologyFixedTime_normalizedSquare η hη w hτ
  have hnorm : ‖w‖^2 = 1+S :=
    (chronologyFixedTime_spatialSquare w).trans (by rw [hw₀])
  have hflat : chronologyFlatForm w w = -1+S := by
    simp only [chronologyFlatForm, ← pow_two, hw₀, S]
  have hb := (abs_le.mp (hB w w)).1
  have herr : -(1/4)*(1+S) ≤ B w w-(-1+S) := by
    rw [hflat] at hb
    nlinarith only [hb, hnorm]
  have hS := normalizedLorentzFrame_spatialSquareBound S (B w w) (1/4)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) le_rfl hw herr
  have hflatE := chronologyFlatForm_pair_time η w
  rw [hτ] at hflatE
  have hb' := (abs_le.mp (hB w (chronologyFixedTimeVector η))).2
  rw [hflatE, chronologyFixedTime_norm_eq η hη, mul_one] at hb'
  exact ⟨by linarith, normalizedLorentzFrame_timePairBound S
    (B w (chronologyFixedTimeVector η)) (1/4) ‖w‖ hS (by norm_num)
    le_rfl (norm_nonneg w) hnorm hb'⟩

/-- At the shifted base the previously paid velocity bound suffices; no
causality of the unmodified velocity for that metric is assumed. -/
theorem chronologyNearFrame_shifted_pair
    (Bshift : SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ)
    (η : ℝ) (hη : η^2=1)
    (hB : ∀ u v, |Bshift u v-chronologyFlatForm u v| ≤ (1/4)*‖u‖*‖v‖)
    (w : SpaceTimeModel) (hτ : chronologyFixedTimeForm η w = 1) (hw : ‖w‖^2 ≤ 3) :
    Bshift w (chronologyFixedTimeVector η) ≤ -(1/2) := by
  have hflat := chronologyFlatForm_pair_time η w
  rw [hτ] at hflat
  have hprice := (abs_le.mp (hB w (chronologyFixedTimeVector η))).2
  rw [hflat, chronologyFixedTime_norm_eq η hη, mul_one] at hprice
  have h2 : ‖w‖ ≤ 2 := by
    by_contra! h
    nlinarith only [hw, h, sq_nonneg (‖w‖-2)]
  linarith

/-- The fixed written time coordinate is increasing on every true future
timelike leg once the common actual reference time direction is picked. -/
theorem chronologyNearFrame_time_derivative_pos
    (B : SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ)
    (η : ℝ) (hη : η^2=1)
    (hB : ∀ u v, |B u v-chronologyFlatForm u v| ≤ (1/4)*‖u‖*‖v‖)
    (w : SpaceTimeModel) (hw : B w w < 0)
    (hfuture : B w (chronologyFixedTimeVector η) < 0) :
    0 < chronologyFixedTimeForm η w := by
  have hηn : η ≠ 0 := by
    intro hz
    rw [hz] at hη
    norm_num at hη
  have hτn : chronologyFixedTimeForm η w ≠ 0 := by
    intro hτ
    rw [chronologyFixedTimeForm_eval] at hτ
    have hw₀ := (mul_eq_zero.mp hτ).resolve_left hηn
    have hN := chronologyFixedTime_spatialSquare w
    have hflat : chronologyFlatForm w w = ‖w‖^2 := by
      rw [hw₀] at hN
      simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hN
      simp [chronologyFlatForm, hw₀, hN, pow_two]
    have hb := (abs_le.mp (hB w w)).1
    rw [hflat] at hb
    nlinarith only [hb, hw, sq_nonneg ‖w‖]
  by_contra! hn
  have hneg := lt_of_le_of_ne hn hτn
  let a := (chronologyFixedTimeForm η w)⁻¹
  have ha : a < 0 := inv_lt_zero'.mpr hneg
  have hta : chronologyFixedTimeForm η (a • w) = 1 := by
    rw [map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hτn
  have hba : B (a • w) (a • w) ≤ 0 := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hw.le
    nlinarith only [h]
  have hp := (chronologyNearFrame_normalized_square_and_pair B η hη hB (a • w) hta hba).2
  simp only [map_smul, smul_apply, smul_eq_mul] at hp
  have hpos := mul_pos_of_neg_of_neg ha hfuture
  linarith

end EMClassification

open scoped BigOperators

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- The same local time-component test with a constant written frame vector
is a test for the original time direction. The only sign input is the
negative pairing of the two actual future directions at this point. -/
theorem chronologyActual_commonTimeDirection
    (g : MetricField M) (hL : LorentzSignature g)
    (x : M) (e v w : TVec x)
    (he : g x e e < 0) (hv : g x v v < 0) (hw : g x w w < 0)
    (hev : g x e v < 0) (hwe : g x w e < 0) :
    g x w v < 0 := by
  obtain ⟨A,hA⟩ := hL x
  have hsym (u z : TVec x) : g x u z = g x z u := by
    rw [hA u z, hA z u]
    simp only [mul_comm]
  by_contra! hn
  let a := g x w v
  let b := -g x w e
  let z : TVec x := a • e+b • v
  have ha : 0 ≤ a := hn
  have hb : 0 < b := neg_pos.mpr hwe
  have hz : g x z z < 0 := by
    have hform : g x z z =
        a^2*g x e e + (2*a*b)*g x e v + b^2*g x v v := by
      simp only [z, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym v e]
      ring
    rw [hform]
    have he' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) he.le
    have he₀ : 0 ≤ 2*a*b := mul_nonneg (mul_nonneg (by norm_num) ha) hb.le
    have hev' := mul_nonpos_of_nonneg_of_nonpos he₀ hev.le
    have hv' := mul_neg_of_pos_of_neg (sq_pos_of_pos hb) hv
    linarith only [he', hev', hv']
  have hp : g x w z = 0 := by
    simp only [z, map_add, map_smul, smul_eq_mul, a, b]
    ring
  exact (actualTimelike_pair_ne_zero g hL x w z hw hz) hp

end EMClassification

open Filter Set
open scoped Topology

namespace EMClassification

variable {E : Type*} [PseudoMetricSpace E]

/-- One genuine closed ball pays all the finitely many continuous
coefficient perturbations at the center and stays in the actual chart. -/
theorem chronologyCommonClosedCoefficientBall
    {i j : Type*} [Finite i] [Finite j]
    (A : i → j → E → ℝ) (x : E) (O : Set E) (δ : ℝ)
    (hO : IsOpen O) (hx : x ∈ O) (hδ : 0 < δ)
    (hA : ∀ a b, ContinuousOn (A a b) O) :
    ∃ r > 0, Metric.closedBall x r ⊆ O ∧
      ∀ z ∈ Metric.closedBall x r, ∀ a b, |A a b z - A a b x| ≤ δ := by
  have hclose : ∀ᶠ z in 𝓝 x, ∀ a b, |A a b z - A a b x| < δ := by
    apply Filter.eventually_all.mpr
    intro a
    apply Filter.eventually_all.mpr
    intro b
    have hh := (hA a b x hx).continuousAt (hO.mem_nhds hx)
    have hv := hh (Metric.ball_mem_nhds (A a b x) hδ)
    exact Filter.mem_of_superset hv (fun z hz => by
      change dist (A a b z) (A a b x) < δ at hz
      change |A a b z - A a b x| < δ
      rwa [Real.dist_eq] at hz)
  have hboth : {z | z ∈ O ∧ ∀ a b, |A a b z - A a b x| < δ} ∈ 𝓝 x :=
    Filter.inter_mem (hO.mem_nhds hx) hclose
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hboth
  have hsub : Metric.closedBall x (r/2) ⊆ Metric.ball x r := by
    intro z hz
    have hle := Metric.mem_closedBall.mp hz
    exact Metric.mem_ball.mpr (by linarith)
  exact ⟨r/2, by linarith, fun z hz => (hball (hsub hz)).1,
    fun z hz a b => ((hball (hsub hz)).2 a b).le⟩

end EMClassification

open Set
open scoped NNReal

namespace EMClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extract the finite derivative bound on the same closed chart ball.
The smooth coefficient only has to be C¹ on an open neighborhood. -/
theorem chronologyClosedChartCoefficient_lipschitz
    (f : E → ℝ) {O K : Set E} (hO : IsOpen O)
    (hK : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K)
    (hKO : K ⊆ O) (hf : ContDiffOn ℝ 1 f O) :
    ∃ C : ℝ≥0, LipschitzOnWith C f K := by
  have hcont : ContinuousOn (fun z => ‖fderiv ℝ f z‖₊) K :=
    (hf.continuousOn_fderiv_of_isOpen hO le_rfl).nnnorm.mono hKO
  obtain ⟨x, _, hx⟩ := hK.exists_isMaxOn hne hcont
  refine ⟨‖fderiv ℝ f x‖₊, Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (f := f) (s := K) ?_ ?_ hconv⟩
  · intro z hz
    exact (hf.differentiableOn (by simp) z (hKO hz)).differentiableAt (hO.mem_nhds (hKO hz))
  · intro z hz
    exact hx hz

end EMClassification

open Set
open scoped NNReal BigOperators

namespace EMClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One radius and one finite Lipschitz loss for the finitely many genuine
entries. No independently chosen metric neighborhoods remain. -/
theorem chronologyClosedChartFamily_lipschitz {ι : Type*} [Fintype ι]
    (A : ι → E → ℝ) {O K : Set E} (hO : IsOpen O)
    (hK : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K) (hKO : K ⊆ O)
    (hA : ∀ i, ContDiffOn ℝ 1 (A i) O) :
    ∃ C : ℝ≥0, ∀ i, LipschitzOnWith C (A i) K := by
  classical
  choose c hc using fun i => chronologyClosedChartCoefficient_lipschitz
    (A i) hO hK hne hconv hKO (hA i)
  let C : ℝ≥0 := ∑ i, c i
  refine ⟨C, fun i => (hc i).weaken ?_⟩
  exact Finset.single_le_sum (fun j _ => (show 0 ≤ c j by positivity)) (Finset.mem_univ i)

end EMClassification

open Set
open scoped BigOperators

namespace EMClassification

variable {X : Type*} [TopologicalSpace X]

/-- Evaluate a finite written metric on two varying written vectors,
with scalar-coefficient continuity transported from the actual frame. -/
theorem chronologyWrittenPair_continuousOn
    (B : X → SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ)
    (P : Set X) (U V : X → SpaceTimeModel)
    (hU : ContinuousOn U P) (hV : ContinuousOn V P)
    (hb : ∀ i j : Fin 4, ContinuousOn
      (fun x => B x (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j)) P) :
    ContinuousOn (fun x => B x (U x) (V x)) P := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hc (w : X → SpaceTimeModel) (hw : ContinuousOn w P) (i : Fin 4) :
      ContinuousOn (fun x => w x i) P :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp_continuousOn hw
  have hs : ContinuousOn
      (fun x => ∑ i : Fin 4, ∑ j : Fin 4, B x (b i) (b j) * U x i * V x j) P :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((hb i j).mul (hc U hU i)).mul (hc V hV j)
  exact hs.congr fun x _ => chronologyFrame_bilinearExpansion (B x) (U x) (V x)

/-- Strictness is joint in the actual chart point and the written
velocity, without assuming that the original curve has continuous velocity. -/
theorem chronologyWrittenStrictCone_open
    (B : X → SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ)
    (V : X → SpaceTimeModel) (P : Set X) (hP : IsOpen P)
    (hV : ContinuousOn V P)
    (hb : ∀ i j : Fin 4, ContinuousOn
      (fun x => B x (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j)) P) :
    IsOpen {y : X × SpaceTimeModel | y.1 ∈ P ∧
      B y.1 y.2 y.2 < 0 ∧ B y.1 y.2 (V y.1) < 0} := by
  let Q : Set (X × SpaceTimeModel) := Prod.fst ⁻¹' P
  have hQ : IsOpen Q := hP.preimage continuous_fst
  have hb' (i j : Fin 4) : ContinuousOn
      (fun y : X × SpaceTimeModel => B y.1 (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j)) Q :=
    (hb i j).comp continuous_fst.continuousOn (fun _ hy => hy)
  have hv' : ContinuousOn (fun y : X × SpaceTimeModel => V y.1) Q :=
    hV.comp continuous_fst.continuousOn (fun _ hy => hy)
  let F : X × SpaceTimeModel → ℝ := fun y => B y.1 y.2 y.2
  let G : X × SpaceTimeModel → ℝ := fun y => B y.1 y.2 (V y.1)
  have hF : ContinuousOn F Q :=
    chronologyWrittenPair_continuousOn (B ∘ Prod.fst) Q Prod.snd Prod.snd
      continuous_snd.continuousOn continuous_snd.continuousOn hb'
  have hG : ContinuousOn G Q :=
    chronologyWrittenPair_continuousOn (B ∘ Prod.fst) Q Prod.snd (V ∘ Prod.fst)
      continuous_snd.continuousOn hv' hb'
  have h₁ := hF.isOpen_inter_preimage hQ (isOpen_Iio : IsOpen (Iio (0 : ℝ)))
  have h₂ := hG.isOpen_inter_preimage hQ (isOpen_Iio : IsOpen (Iio (0 : ℝ)))
  convert h₁.inter h₂ using 1
  apply Set.ext
  intro y
  change (y.1 ∈ P ∧ F y < 0 ∧ G y < 0) ↔
    (y.1 ∈ P ∧ F y < 0) ∧ (y.1 ∈ P ∧ G y < 0)
  tauto

end EMClassification

open Set
open scoped Topology

namespace EMClassification

theorem chronologyWrittenCone_positiveScale
    (B : SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ)
    (v e : SpaceTimeModel) (a : ℝ) (ha : 0 < a)
    (he : B e e < 0 ∧ B e v < 0) :
    B (a • e) (a • e) < 0 ∧ B (a • e) v < 0 := by
  constructor
  · simp only [map_smul, smul_apply, smul_eq_mul]
    have hh := mul_neg_of_pos_of_neg (mul_pos ha ha) he.1
    nlinarith only [hh]
  · simp only [map_smul, smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg ha he.2

/-- On a sufficiently small rectangle around a genuine strictly
future timelike chart point/direction, both strict inequalities hold
for all points and all directions in the rectangle. -/
theorem chronologyWrittenOpen_rectangular
    {P : Set (SpaceTimeModel × SpaceTimeModel)} (hP : IsOpen P)
    {q e : SpaceTimeModel} (hq : (q,e) ∈ P) :
    ∃ r > 0, ∀ x ∈ Metric.ball q r, ∀ w ∈ Metric.ball e r, (x,w) ∈ P := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hP.mem_nhds hq)
  refine ⟨r,hr,?_⟩
  intro x hx w hw
  apply hsub
  change dist (x,w) (q,e) < r
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨hx,hw⟩

end EMClassification

open Set
open scoped NNReal

namespace EMClassification

/-- A single closed Euclidean ball pays every local coefficient condition
of the opening argument. Its actual-frame inputs are precisely the smooth
component and continuous-direction readbacks, and the center calculation. -/
theorem chronologyWrittenOpeningNeighborhood
    (B : SpaceTimeModel → SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ)
    (V : SpaceTimeModel → SpaceTimeModel) (O : Set SpaceTimeModel)
    (hO : IsOpen O) (h0 : 0 ∈ O) (hV : ContinuousOn V O) (η : ℝ)
    (hcenter : ∀ u v, B 0 u v = chronologyFlatForm u v)
    (he : B 0 (chronologyFixedTimeVector η) (chronologyFixedTimeVector η) < 0 ∧
      B 0 (chronologyFixedTimeVector η) (V 0) < 0)
    (hB : ∀ i j : Fin 4, ContDiffOn ℝ 1
      (fun z => B z (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j)) O) :
    ∃ r > 0, ∃ C : ℝ≥0,
      let P := Metric.closedBall (0 : SpaceTimeModel) r
      P ⊆ O ∧
      (∀ z ∈ P, B z (chronologyFixedTimeVector η) (chronologyFixedTimeVector η) < 0 ∧
        B z (chronologyFixedTimeVector η) (V z) < 0) ∧
      (∀ z ∈ P, ∀ u v, |B z u v-chronologyFlatForm u v| ≤ (1/4)*‖u‖*‖v‖) ∧
      (∀ i j : Fin 4, LipschitzOnWith C
        (fun z => B z (EuclideanSpace.basisFun (Fin 4) ℝ i)
          (EuclideanSpace.basisFun (Fin 4) ℝ j)) P) := by
  let e := chronologyFixedTimeVector η
  let S := {x : SpaceTimeModel × SpaceTimeModel |
    x.1 ∈ O ∧ B x.1 x.2 x.2 < 0 ∧ B x.1 x.2 (V x.1) < 0}
  let Q := (fun z : SpaceTimeModel => (z,e)) ⁻¹' S
  have hS : IsOpen S :=
    chronologyWrittenStrictCone_open B V O hO hV (fun i j => (hB i j).continuousOn)
  have hQ : IsOpen Q := hS.preimage (continuous_id.prodMk continuous_const)
  have hq0 : 0 ∈ Q := ⟨h0,he⟩
  have hQO : Q ⊆ O := fun _ h => h.1
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  obtain ⟨r,hr,hP,hclose⟩ := chronologyCommonClosedCoefficientBall
    (fun i j z => B z (b i) (b j)) 0 Q (1/64)
    hQ hq0 (by norm_num) (fun i j => (hB i j).continuousOn.mono hQO)
  let P := Metric.closedBall (0 : SpaceTimeModel) r
  have hPO : P ⊆ O := hP.trans hQO
  have hn : P.Nonempty := ⟨0,Metric.mem_closedBall_self hr.le⟩
  obtain ⟨C,hC⟩ := chronologyClosedChartFamily_lipschitz
    (fun ij : Fin 4 × Fin 4 => fun z => B z (b ij.1) (b ij.2))
    hO (isCompact_closedBall 0 r) hn (convex_closedBall 0 r) hPO
    (fun ij => hB ij.1 ij.2)
  refine ⟨r,hr,C,hPO,fun z hz => (hP hz).2,?_,fun i j => hC (i,j)⟩
  intro z hz u v
  have hD (i j : Fin 4) : |(B z-B 0) (b i) (b j)| ≤ 1/64 := by
    simpa only [sub_apply] using hclose z hz i j
  have h := chronologyFrame_actualBilinearBound (B z-B 0) (1/64) (by norm_num) hD u v
  simpa only [sub_apply, hcenter, show (16:ℝ)*(1/64)=1/4 by norm_num] using h

end EMClassification

#print axioms EMClassification.chronologyFixedTimeForm_eval
#print axioms EMClassification.chronologyFixedTime_norm_eq
#print axioms EMClassification.chronologyFixedTime_spatialSquare
#print axioms EMClassification.chronologyFixedTime_normalizedSquare
#print axioms EMClassification.chronologyFrame_coord_le_norm
#print axioms EMClassification.chronologyFrame_bilinearExpansion
#print axioms EMClassification.chronologyFrame_actualBilinearBound
#print axioms EMClassification.chronologyFlatForm_pair_time
#print axioms EMClassification.chronologyFlatForm_choose_futureTime
#print axioms EMClassification.chronologyNearFrame_normalized_square_and_pair
#print axioms EMClassification.chronologyNearFrame_shifted_pair
#print axioms EMClassification.chronologyNearFrame_time_derivative_pos
#print axioms EMClassification.chronologyActual_commonTimeDirection
#print axioms EMClassification.chronologyCommonClosedCoefficientBall
#print axioms EMClassification.chronologyClosedChartCoefficient_lipschitz
#print axioms EMClassification.chronologyClosedChartFamily_lipschitz
#print axioms EMClassification.chronologyWrittenPair_continuousOn
#print axioms EMClassification.chronologyWrittenStrictCone_open
#print axioms EMClassification.chronologyWrittenCone_positiveScale
#print axioms EMClassification.chronologyWrittenOpen_rectangular
#print axioms EMClassification.chronologyWrittenOpeningNeighborhood
