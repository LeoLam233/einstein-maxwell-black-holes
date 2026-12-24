import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_SIDE_JET_TRUE_SMOOTH_LIP
import TOD6_HORIZON_ACTUAL_CORNER_SAME_LIP_OPEN_SIDE_CLOSURE_R3

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
local notation "X" => SpaceModel × ℝ
local notation "J" => ℝ × (X →L[ℝ] ℝ)
local notation "Hs" => X →L[ℝ] X →L[ℝ] ℝ

/-- Centered consumer of the original lip: the IFT reads the actual
lip height and actual common boundary time, not another zero. -/
theorem horizon_corner_actual_same_lip_and_time_smooth_on_common_ball
    (a u : SpaceModel → ℝ) (v top : ℝ) (hv : 0 < v) (_hTop : 0 < top)
    (ha₀ : a 0 = 0) (K : NNReal) (ha : LipschitzOnWith K a (closedBall 0 v))
    (O : Set X) (hO : IsOpen O) (hO0 : (0:X) ∈ O)
    (P Q : X → J) (hP : ContDiffOn ℝ ∞ P O) (hQ : ContDiffOn ℝ ∞ Q O)
    (f g : X → ℝ) (hfc : Continuous f) (hgc : Continuous g)
    (hLip : ∀ y ∈ closedBall (0:SpaceModel) v,
      a y < top ∧ f (y,a y) = u y ∧ g (y,a y) = u y)
    (F G : X × J → Hs) (hF : Continuous F) (hG : Continuous G)
    (κ : ℝ) (hκ : 0 < κ)
    (hSide : ∀ x ∈ O ∩ originalWedgeEpigraph a (closedBall (0:SpaceModel) v) top,
      P x = normOriginalWedgeFirstJet f x ∧ Q x = normOriginalWedgeFirstJet g x ∧
      (DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (fderiv ℝ f) x) ∧
      (DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (fderiv ℝ g) x) ∧
      fderiv ℝ (fderiv ℝ f) x = F (x,normOriginalWedgeFirstJet f x) ∧
      fderiv ℝ (fderiv ℝ g) x = G (x,normOriginalWedgeFirstJet g x) ∧
      κ ≤ fderiv ℝ f x (0,1)-fderiv ℝ g x (0,1)) :
    ∃ r > (0:ℝ), ContDiffOn ℝ ∞ a (ball 0 r) ∧ ContDiffOn ℝ ∞ u (ball 0 r) := by
  let B := ball (0:SpaceModel) v
  let W := O ∩ originalWedgeEpigraph a B top
  have hAc : ContinuousOn a B := ha.continuousOn.mono ball_subset_closedBall
  have hB : ∀ᶠ y : SpaceModel in 𝓝 0, y ∈ B := ball_mem_nhds 0 hv
  have hA₀ := (hAc 0 (mem_ball_self hv)).continuousAt hB
  have hPair : ContinuousAt (fun y : SpaceModel => (y,a y)) 0 := continuousAt_id.prodMk hA₀
  have hPairIn : ∀ᶠ y in 𝓝 (0:SpaceModel), (y,a y) ∈ O := by
    have h0 : (0,a 0) ∈ O := by rw [ha₀]; exact hO0
    exact hPair.tendsto.eventually (hO.mem_nhds h0)
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (hB.and hPairIn)
  have hW : IsOpen W := by
    have h1 : IsOpen (originalWedgeEpigraph a B top) := by
      let Y : Set X := Prod.fst ⁻¹' B
      let Z := fun x : X => (a x.1,x.2)
      have hY : IsOpen Y := isOpen_ball.preimage continuous_fst
      have hZ : ContinuousOn Z Y :=
        (hAc.comp continuous_fst.continuousOn (fun _ h => h)).prodMk continuous_snd.continuousOn
      have hSep : IsOpen {p : ℝ × ℝ | p.1 < p.2} := isOpen_lt continuous_fst continuous_snd
      have hE : originalWedgeEpigraph a B top = (Y ∩ Z ⁻¹' {p : ℝ × ℝ | p.1 < p.2}) ∩ {x : X | x.2 < top} := by
        ext x
        change (x.1 ∈ B ∧ a x.1 < x.2 ∧ x.2 < top) ↔ (x.1 ∈ B ∧ a x.1 < x.2) ∧ x.2 < top
        tauto
      rw [hE]
      exact (hZ.isOpen_inter_preimage hY hSep).inter (isOpen_lt continuous_snd continuous_const)
    exact hO.inter h1
  have hOld : W ⊆ O ∩ originalWedgeEpigraph a (closedBall (0:SpaceModel) v) top := by
    intro x hx
    obtain ⟨hO',hB',hlo,hhi⟩ := (show x ∈ O ∧ x.1 ∈ B ∧ a x.1 < x.2 ∧ x.2 < top from hx)
    exact ⟨hO',ball_subset_closedBall hB',hlo,hhi⟩
  have hTr (y : SpaceModel) (hy : y ∈ ball (0:SpaceModel) r) :
      (y,a y) ∈ O∩closure W ∧ f (y,a y) = u y ∧ g (y,a y) = u y := by
    obtain ⟨hb,ho⟩ := hR hy
    obtain ⟨hU,hf,hg⟩ := hLip y (ball_subset_closedBall hb)
    exact ⟨⟨ho,horizon_corner_same_lip_in_closure_written_open_side a B O hO y hb ho top hU⟩,hf,hg⟩
  have hSmooth (y : SpaceModel) (hy : y ∈ ball (0:SpaceModel) r) :
      ContDiffAt ℝ ∞ a y ∧ ContDiffAt ℝ ∞ u y :=
    horizon_corner_actual_smooth_side_jet_produces_true_smooth_lip a u y (ball 0 r) isOpen_ball
    hy O W hO hW P Q f g F G hP hQ hF hG
      (fun x hx => (hSide x (hOld hx)).1)
      (fun x hx => (hSide x (hOld hx)).2.1)
      (fun x hx => (hSide x (hOld hx)).2.2.1)
      (fun x hx => (hSide x (hOld hx)).2.2.2.1)
      (fun x hx => (hSide x (hOld hx)).2.2.2.2.1)
      (fun x hx => (hSide x (hOld hx)).2.2.2.2.2.1)
      (hAc.mono (fun _ hy => (hR hy).1)) hfc hgc hTr κ hκ
      (fun x hx => (hSide x (hOld hx)).2.2.2.2.2.2)
  exact ⟨r,hr,fun y hy => (hSmooth y hy).1.contDiffWithinAt,fun y hy => (hSmooth y hy).2.contDiffWithinAt⟩

end
end EMClassification
#print axioms EMClassification.horizon_corner_actual_same_lip_and_time_smooth_on_common_ball
