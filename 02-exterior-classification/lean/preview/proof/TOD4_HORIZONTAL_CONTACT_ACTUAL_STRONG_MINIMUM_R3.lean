import TOD4_HORIZONTAL_CONTACT_SAME_CHART_COEFFICIENTS
import TOD4_HORIZONTAL_CONTACT_ACTUAL_PHYSICAL_WEAK_PRODUCER_R3
import TOD6_HORIZON_ACTUAL_WEAK_STRONG_MINIMUM_R2

/-! The C30R contact lemma's strong-minimum step on the true
horizontal chart. A contact point forces the very same q to
vanish in an open neighborhood; there is no chart energy premise. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section

theorem actualHorizontalContact_same_physical_local_vanish
    (h : SpatialCov2) (N q : SpaceModel→ℝ) (Z : SpaceModel→Ix3→ℝ) (C R : ℝ)
    (hR : 0<R) (qZero : q 0=0)
    (hh : ∀ i j,ContDiffOn ℝ ∞ (fun x=>h x i j) (ball (0:SpaceModel) R))
    (hS : ∀ x∈ball (0:SpaceModel) R,(h x).transpose=h x)
    (hdet : ∀ x∈ball (0:SpaceModel) R,0<(h x).det)
    (hN : ContDiffOn ℝ ∞ N (ball (0:SpaceModel) R)) (hN₀ : ∀ x∈ball (0:SpaceModel) R,0<N x)
    (hq : ContDiffOn ℝ ∞ q (ball (0:SpaceModel) R)) (hq₀ : ∀ x∈ball (0:SpaceModel) R,0≤q x)
    (hZ : ∀ i,ContDiffOn ℝ ∞ (fun x=>Z x i) (ball (0:SpaceModel) R))
    (hE : ∀ x∈ball (0:SpaceModel) R,∃ E : Matrix Ix3 Ix3 ℝ,IsUnit E.det ∧ E.transpose*h x*E=1 ∧
      actualHorizontalIntrinsicDivergence h (actualHorizontalContactIntrinsicCurrent h N q Z) x≤
        C*Tod3.PairedGeometry.sq3 (E.transpose *ᵥ (fun i=>fderiv ℝ q x (horizontalSpatialAxis i)))) :
    ∃ r>0,EqOn q 0 (ball (0:SpaceModel) r) := by
  let U := ball (0:SpaceModel) R
  let ρ := actualHorizontalChartDensity h
  let d := min (R/8) (1/2)
  have hd : 0<d := lt_min (by positivity) (by norm_num)
  have hd₁ : d≤1 := (min_le_right _ _).trans (by norm_num)
  have hd₂ : d≤R/8 := min_le_left _ _
  have hσ : 2*d<R := by linarith only [hd₂,hR]
  let s := (2*d+R)/2
  have hrs : 2*d<s := by dsimp [s]; linarith only [hσ]
  have hs : 0<s := (by positivity : 0<2*d).trans hrs
  have hsR : s<R := by dsimp [s]; linarith only [hσ]
  let K := closedBall (0:SpaceModel) (2*d)
  let μ := (volume : Measure SpaceModel).restrict K
  have hKU : K⊆U := closedBall_subset_ball hσ
  obtain ⟨P⟩ := actualHorizontalContact_physical_density_and_weak h N q Z C (2*d) s R hrs hs hsR
    hh hS hdet hN hN₀ hq hq₀ hZ hE
  have hI : ∀ i j,ContDiffOn ℝ ∞ (fun x=>actualHorizontalInverseMetric h x i j) U :=
    actualMatrix_inverse_coefficient_contDiffOn U h hh (fun x hx=>(hdet x hx).ne')
  have hρ : ContDiffOn ℝ ∞ ρ U :=
    (actualMatrix_det_contDiffOn U h hh).sqrt (fun x hx=>(hdet x hx).ne')
  have hρ₀ (x : SpaceModel) (hx : x∈U) : 0<ρ x := Real.sqrt_pos.2 (hdet x hx)
  have hFrame (x : SpaceModel) (hx : x∈U) :
      ∃ E : Matrix Ix3 Ix3 ℝ,IsUnit E.det ∧ E.transpose*h x*E=1 := by
    obtain ⟨E,e,hg,_⟩ := hE x hx
    exact ⟨E,e,hg⟩
  obtain ⟨ell,hell,M,hM,B,hB,J,hJ,hMA,hMb,hMc,hA,hb,hc,hEll⟩ :=
    actualHorizontalContact_same_chart_coefficients h ρ N q Z C (2*d) P U isOpen_ball
      hKU hI hρ hN hρ₀ hN₀ hq hZ hFrame
  have pZero : P.v 0=0 := (P.same 0 (mem_closedBall_self (by positivity))).eq_of_nhds.trans qZero
  let A := actualContactPrincipalMatrix (actualHorizontalInverseMetric h) ρ N
  let b := contactCoordinateFluxDrift ρ N Z
  let c := contactCoordinateSourceDrift (actualHorizontalInverseMetric h) ρ P.v C
  have Q := horizon_actual_nonnegative_weak_zero_on_smaller_ball A b c (fun _=>0) P.v P.vLip
    P.vBounds pZero hd hd₁ hell hM hB hJ (show (0:ℝ)≤0 from le_rfl)
    hMA hMb hMc aestronglyMeasurable_const hA hb hc
    (Eventually.of_forall (fun _=>le_of_eq abs_zero)) hEll
    (fun f L hf hP hK=>by simpa only [zero_mul,add_zero,A,b,c] using P.weak_test f L hf hP hK)
  refine ⟨d/4,by positivity,?_⟩
  intro x hx
  have hx' : x∈K := ball_subset_closedBall ((ball_subset_ball (by linarith only [hd] : d/4≤2*d)) hx)
  exact (P.same x hx').eq_of_nhds.symm.trans (Q hx)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontalContact_same_physical_local_vanish
