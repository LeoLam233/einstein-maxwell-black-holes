import TOD2_NORM_ORIGINAL_DUAL_BASIS_TRACE_R2

/-! Ricci trace in the same original (n,J e) frame, using
its precomputed genuine dual. Keep ordinary h⁻¹ entries explicit. -/
namespace EMClassification
open Matrix Set Filter Function
open scoped BigOperators Matrix Topology
noncomputable section
set_option maxHeartbeats 740000
set_option maxRecDepth 4200
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_original_dual_frame_trace_sum
    (G : Cov2) (z : F) (h : Matrix Ix3 Ix3 ℝ) (e W : Ix4→F) :
    (∑a:Ix4,normCutDualFrameRow G z h e a (W a))=
      -chartB G z (W 0) (e 0)+∑a:Ix3,∑b:Ix3,h⁻¹ a b*chartB G z (W a.succ) (e b.succ) := by
  rw [Fin.sum_univ_succ,norm_cut_dual_frame_read_negative]
  apply congrArg (fun r:ℝ=>-chartB G z (W 0) (e 0)+r)
  exact Finset.sum_congr rfl (fun a _=>norm_cut_dual_frame_read_spatial G z h e (W a.succ) a)

theorem norm_actual_original_Ricci_in_same_cut_frame
    (G : Cov2) (j : E→F) (h : SpatialCov2) (x : E) (N : F)
    (M : MetricConnectionAt G (j x)) (near : ∀ᶠ y in 𝓝 (j x),MetricConnectionAt G y)
    (hN : chartB G (j x) N N= -1)
    (orth : ∀u,chartB G (j x) N (fderiv ℝ j x u)=0)
    (eh : ∀i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k))
    (inv : IsUnit (h x).det) (i j₀ : Ix4) :
    let e : Ix4→F := Fin.cases N (fun i=>(fderiv ℝ j x) (endUnitAxis i))
    let R (a b c d : Ix4) := normLowerCurvature G (j x) (e a) (e b) (e c) (e d)
    normFramePullMat (normFrameRows e) (Matrix.of (ricci G (j x))) i j₀ =
      -R 0 j₀ i 0 + ∑k:Ix3,∑l:Ix3,(h x)⁻¹ k l*R k.succ j₀ i l.succ := by
  intro e R
  let A := normCurvatureOnFirst G (j x) (e j₀) (e i)
  let φ := normCutDualFrameRow G (j x) (h x) e
  have eq : normFramePullMat (normFrameRows e) (Matrix.of (ricci G (j x))) i j₀=normAxisTrace A := by
    calc
      _ = ∑a,∑b,ricci G (j x) a b*e i a*e j₀ b :=
        norm_matrix_pair_as_actual_frame_pull (Matrix.of (ricci G (j x))) e i j₀
      _ = _ := (norm_full_actual_axis_curvature_trace G (j x) (e i) (e j₀) M near).symm
  have exp : ∀v:F,v=∑k,φ k v • e k :=
    norm_cut_original_dual_frame_expansion G j h x N M hN orth eh inv
  exact eq.trans ((norm_axis_trace_in_any_expanding_basis A e φ exp).trans
    (norm_original_dual_frame_trace_sum G (j x) (h x) e (fun a=>A (e a))))

end
end EMClassification
#print axioms EMClassification.norm_original_dual_frame_trace_sum
#print axioms EMClassification.norm_actual_original_Ricci_in_same_cut_frame

