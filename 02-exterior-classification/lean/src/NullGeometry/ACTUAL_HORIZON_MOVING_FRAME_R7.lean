import TOD6_ACTUAL_HORIZON_DIRECTION_AXIS_R3
import TOD6_ACTUAL_HORIZON_ORTHONORMAL_SEED

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Original chart Gram construction around the recurrent center,
choosing a time axis parallel to the actual time direction. -/
theorem actual_horizon_moving_lorentz_frame (p : M) :
    let e := extChartAt STModel p
    let x := e p
    let G := chartB (coordTensor H.g p)
    let dir := fun y => chartForward p (e.symm y) (H.timeDirection (e.symm y))
    ∃ q : Fin 4 → SpaceTimeModel → SpaceTimeModel,
      (∀ i, ContinuousAt (q i) x) ∧
      (∀ᶠ y in 𝓝 x, ∀ i j, G y (q i y) (q j y) = if i=j then horizonLorentzFrameSign i else 0) ∧
      (∀ᶠ y in 𝓝 x, ∃ r : ℝ, 0 < r ∧ q 0 y = r • dir y) := by
  dsimp only
  let e := extChartAt STModel p
  let x := e p
  let G := chartB (coordTensor H.g p)
  let dir := fun y => chartForward p (e.symm y) (H.timeDirection (e.symm y))
  have hx : x ∈ e.target := e.map_source (mem_extChartAt_source p)
  have hT : G x (dir x) (dir x) < 0 := H.actualWritten_horizon_direction_energy p hx
  let J := fun y => horizonForgetBilinear (G y)
  let a := (Real.sqrt |G x (dir x) (dir x)|)⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hT.ne))
  let t := fun y => a • dir y
  let q₀ := t x
  have hu : G x q₀ q₀ = -1 := horizonLorentzNormalize_neg (J x) hT
  obtain ⟨s,hs₀,hs⟩ := H.actual_horizon_orthonormal_seed p q₀ hu
  have hd : ContinuousAt dir x :=
    (H.direction_continuous p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hx)
  have ht : ContinuousAt t x := (continuousAt_const (y:=a)).smul hd
  change ∀ i j, G x (s i) (s j) = if i = j then 1 else 0 at hs
  change ∀ i, G x q₀ (s i) = 0 at hs₀
  obtain ⟨q₀',q₁',q₂',q₃',_,hTime,hc,hGram⟩ :=
    horizon_lorentz_four_frame_from_time (G:=G) (x:=x) (H.actualWritten_horizon_joint_at p hx)
      q₀ (s 0) (s 1) (s 2) t ht rfl hu
      (by simpa only [ite_true] using hs 0 0) (by simpa only [ite_true] using hs 1 1) (by simpa only [ite_true] using hs 2 2)
      (hs₀ 0) (hs₀ 1) (hs₀ 2) (by simpa using hs 0 1)
      (by simpa using hs 0 2) (by simpa using hs 1 2)
  let q : Fin 4 → SpaceTimeModel → SpaceTimeModel :=
    Fin.cases q₀' (Fin.cases q₁' (Fin.cases q₂' (fun _ => q₃')))
  refine ⟨q,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2
  · filter_upwards [hGram] with y hY
    have hSym : ∀ v w, G y v w = G y w v := chartB_symm H.g H.lorentz p y
    rcases hY with ⟨h00,h11,h22,h33,h01,h02,h03,h12,h13,h23⟩
    intro i j
    have h10 := (hSym (q₁' y) (q₀' y)).trans h01
    have h20 := (hSym (q₂' y) (q₀' y)).trans h02
    have h30 := (hSym (q₃' y) (q₀' y)).trans h03
    have h21 := (hSym (q₂' y) (q₁' y)).trans h12
    have h31 := (hSym (q₃' y) (q₁' y)).trans h13
    have h32 := (hSym (q₃' y) (q₂' y)).trans h23
    fin_cases i <;> fin_cases j
    · change G y (q₀' y) (q₀' y) = (if (0:Fin 4)=0 then horizonLorentzFrameSign 0 else 0)
      rw [h00]
      norm_num [horizonLorentzFrameSign]
    · change G y (q₀' y) (q₁' y) = (if (0:Fin 4)=1 then horizonLorentzFrameSign 0 else 0)
      rw [h01]
      norm_num [horizonLorentzFrameSign]
    · change G y (q₀' y) (q₂' y) = (if (0:Fin 4)=2 then horizonLorentzFrameSign 0 else 0)
      rw [h02]
      norm_num [horizonLorentzFrameSign]
    · change G y (q₀' y) (q₃' y) = (if (0:Fin 4)=3 then horizonLorentzFrameSign 0 else 0)
      rw [h03]
      norm_num [horizonLorentzFrameSign]
    · change G y (q₁' y) (q₀' y) = (if (1:Fin 4)=0 then horizonLorentzFrameSign 1 else 0)
      rw [h10]
      norm_num [horizonLorentzFrameSign]
    · change G y (q₁' y) (q₁' y) = (if (1:Fin 4)=1 then horizonLorentzFrameSign 1 else 0)
      rw [h11]
      norm_num [horizonLorentzFrameSign]
    · change G y (q₁' y) (q₂' y) = (if (1:Fin 4)=2 then horizonLorentzFrameSign 1 else 0)
      rw [h12]
      norm_num [horizonLorentzFrameSign]
    · change G y (q₁' y) (q₃' y) = (if (1:Fin 4)=3 then horizonLorentzFrameSign 1 else 0)
      rw [h13]
      norm_num [horizonLorentzFrameSign]
    · change G y (q₂' y) (q₀' y) = (if (2:Fin 4)=0 then horizonLorentzFrameSign 2 else 0)
      rw [h20]
      norm_num [horizonLorentzFrameSign]
    · change G y (q₂' y) (q₁' y) = (if (2:Fin 4)=1 then horizonLorentzFrameSign 2 else 0)
      rw [h21]
      norm_num [horizonLorentzFrameSign]
    · change G y (q₂' y) (q₂' y) = (if (2:Fin 4)=2 then horizonLorentzFrameSign 2 else 0)
      rw [h22]
      norm_num [horizonLorentzFrameSign]
    · change G y (q₂' y) (q₃' y) = (if (2:Fin 4)=3 then horizonLorentzFrameSign 2 else 0)
      rw [h23]
      norm_num [horizonLorentzFrameSign]
    · change G y (q₃' y) (q₀' y) = (if (3:Fin 4)=0 then horizonLorentzFrameSign 3 else 0)
      rw [h30]
      norm_num [horizonLorentzFrameSign]
    · change G y (q₃' y) (q₁' y) = (if (3:Fin 4)=1 then horizonLorentzFrameSign 3 else 0)
      rw [h31]
      norm_num [horizonLorentzFrameSign]
    · change G y (q₃' y) (q₂' y) = (if (3:Fin 4)=2 then horizonLorentzFrameSign 3 else 0)
      rw [h32]
      norm_num [horizonLorentzFrameSign]
    · change G y (q₃' y) (q₃' y) = (if (3:Fin 4)=3 then horizonLorentzFrameSign 3 else 0)
      rw [h33]
      norm_num [horizonLorentzFrameSign]
  · have ht1 : ContinuousAt (fun y => G y (t y) (t y)) x :=
      H.actualWritten_horizon_joint_at p hx ht ht
    have hneg : ∀ᶠ y in 𝓝 x, G y (t y) (t y) < 0 :=
      ht1.tendsto (isOpen_Iio.mem_nhds (by change G x q₀ q₀ < 0; rw [hu]; norm_num))
    filter_upwards [hneg] with y hy
    refine ⟨(Real.sqrt |G y (t y) (t y)|)⁻¹*a, ?_, ?_⟩
    · exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hy.ne))) ha
    · change q₀' y = _
      rw [hTime]
      change (Real.sqrt |G y (t y) (t y)|)⁻¹ • (a • dir y) = _
      rw [smul_smul]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_moving_lorentz_frame

