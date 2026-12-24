import TOD4_HORIZON_ACTUAL_SAME_ORIGINAL_GRAPH_C1_H2
import TOD4_SCHAUDER_ACTUAL_CHOLESKY_COORDINATES

/-! Raw C∞ coefficients, their exact symmetric positive
principal matrix, and the graph's actual product range.
All are on the same Lorentzian box and same original b. -/
namespace EMClassification
open Set Filter Function MeasureTheory Metric TopologicalSpace Tod4 Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

theorem actual_box_original_lower_graph_raw_C2_coefficients (D : H.ActualHorizonGraphBox p V) :
    let G := nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
    let A := fun (i j : Ix3) (Z : SpaceModel×ℝ)=>horizonPhysicalGraphA G Z.1 i Z.2 j
    let C := fun (i : Ix3) (Z : SpaceModel×ℝ)=>horizonPhysicalGraphC G Z.1 i Z.2
    ∃ (O : Set (SpaceModel×ℝ)),IsOpen O ∧ ∃ d>0,
      closedBall (0:SpaceModel×ℝ) d⊆O ∧ ∃ r>0,
      MapsTo (fun x=>(x,D.b x)) (closedBall (0:SpaceModel) r) (closedBall (0:SpaceModel×ℝ) d) ∧
      (∀ i j,ContDiffOn ℝ ∞ (A i j) O) ∧ (∀ i,ContDiffOn ℝ ∞ (C i) O) ∧
      (∀ q i j,A i j q=A j i q) ∧
      ∀ q∈closedBall (0:SpaceModel×ℝ) d,∀ v : Tangent,
        v≠0→0<spinPhysicalQuadratic (fun i j=>A i j q) v := by
  intro G A C
  let z := extChartAt STModel p p
  let Y := fun Q : SpaceModel×ℝ=>fluxBoxFrame 1 (by norm_num) (Q.2,Q.1)
  let X := fun a : SpaceTimeModel=>z+D.L a
  let O := X ⁻¹' (extChartAt STModel p).target
  let U := Y ⁻¹' O
  have hX : Continuous X := continuous_const.add D.L.continuous
  have hY : Continuous Y := (fluxBoxFrame 1 (by norm_num)).continuous.comp
    (continuous_snd.prodMk continuous_fst)
  have OU : IsOpen U := ((isOpen_extChartAt_target p).preimage hX).preimage hY
  have hU₀ : (0:SpaceModel×ℝ)∈U := by
    change X (Y 0)∈(extChartAt STModel p).target
    have a : Y 0=0 := (fluxBoxFrame 1 (by norm_num)).map_zero
    rw [a]
    simpa only [X,map_zero,add_zero] using mem_extChartAt_target p
  have hg := fun i j=>horizon_actual_affineMetric_smooth_on_written_domain H.g H.g_smooth p z D.L i j
  have hd (x : SpaceTimeModel) (hx : x∈O) : (G x).det<0 :=
    nullArea_affineMetric_det_negative _ _ _ _ (actualWritten_lorentz_det_negative H.g H.lorentz p hx)
  obtain ⟨a,ha,Ka⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (OU.mem_nhds hU₀)
  obtain ⟨b,hb,c,hc,E⟩ := D.actual_box_uniform_appendix_symbol
  let d := min a b
  have hd₀ : 0<d := lt_min ha hb
  let r := d/((D.C:ℝ)+1)
  have hn : 0<(D.C:ℝ)+1 := by positivity
  have hr : 0<r := div_pos hd₀ hn
  have rd : r≤d := div_le_self hd₀.le (le_add_of_nonneg_left D.C.coe_nonneg)
  have hrd : (D.C:ℝ)*r≤d := by
    unfold r
    rw [←mul_div_assoc,div_le_iff₀ hn]
    nlinarith only [hd₀]
  have maps : MapsTo (fun x=>(x,D.b x)) (closedBall (0:SpaceModel) r) (closedBall (0:SpaceModel×ℝ) d) := by
    intro x hx
    have hx' : ‖x‖≤r := by simpa only [mem_closedBall,dist_zero_right] using hx
    have dl := D.lip.dist_le_mul x 0
    rw [D.center,Real.dist_eq,sub_zero,dist_zero_right] at dl
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
    exact ⟨hx'.trans rd,(dl.trans (mul_le_mul_of_nonneg_left hx' D.C.coe_nonneg)).trans hrd⟩
  have hSym : ∀ y i j,G y i j=G y j i :=
    nullArea_affineMetric_symm (coordTensor H.g p) z D.L (coordTensor_symm H.g H.lorentz p)
  have invSym (y : SpaceTimeModel) : ((G y)⁻¹).transpose=(G y)⁻¹ := by
    have h : (G y).transpose=G y := Matrix.ext (fun i j=>hSym y j i)
    rw [Matrix.transpose_nonsing_inv,h]
  have coeff := horizon_appendix_actual_coefficient_smooth G hg hd
  refine ⟨U,OU,d,hd₀,(closedBall_subset_closedBall (min_le_left _ _)).trans Ka,
    r,hr,maps,coeff.1,coeff.2,?_,?_⟩
  · intro q i j
    unfold A horizonPhysicalGraphA
    change chartVolumeDensity G (Y q)*((G (Y q))⁻¹) j.succ i.succ=_
    rw [show ((G (Y q))⁻¹) j.succ i.succ=((G (Y q))⁻¹) i.succ j.succ from
      congrArg (fun B : Matrix Ix4 Ix4 ℝ=>B i.succ j.succ) (invSym (Y q))]
  · intro q hq v v₀
    let w : SpaceModel := WithLp.toLp 2 v
    have w₀ : w≠0 := by
      intro e
      apply v₀
      exact congrArg WithLp.ofLp e
    have wP : 0<c*‖w‖^2 := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr w₀))
    apply wP.trans_le
    have e := E q (closedBall_subset_closedBall (min_le_right _ _) hq) w
    convert e using 1
    unfold spinPhysicalQuadratic
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change A i j q*v i*v j=A i j q*v j*v i
    ring

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_box_original_lower_graph_raw_C2_coefficients
