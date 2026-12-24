import TOD2_NORM_ORIGINAL_NONORTHOGONAL_RICCI_TRACE_R5
import TOD2_NORM_COMPLETE_LORENTZ_CURVATURE_R2

/-! Actual Rm at the original cut, with the h⁻¹ correction to
the Euclidean abbreviation in the manuscript. The correction
has no derivative cost and all constants are fixed before a ray. -/
namespace EMClassification
open Matrix Set Filter Function
open scoped BigOperators Matrix ContDiff Topology Manifold
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 4350
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_cut_trace_curvature_solve_normal
    (R : Ix4→Ix4→Ix4→Ix4→ℝ) (Ric : Ix4→Ix4→ℝ) (h : Matrix Ix3 Ix3 ℝ)
    (S C B A : ℝ) (s0 : 0≤S) (c0 : 0≤C) (b0 : 0≤B) (a0 : 0≤A)
    (swap₁ : ∀a b c d,R a b c d= -R b a c d)
    (swap₂ : ∀a b c d,R a b c d= -R a b d c)
    (pair : ∀a b c d,R a b c d=R c d a b)
    (sp : ∀i j k l : Ix3,|R i.succ j.succ k.succ l.succ|≤S)
    (mix : ∀i j k : Ix3,|R i.succ j.succ 0 k.succ|≤C)
    (inverse : ∀k l,|h⁻¹ k l|≤A)
    (rr : ∀i j : Ix3,Ric i.succ j.succ= -R 0 j.succ 0 i.succ+
      ∑k:Ix3,∑l:Ix3,h⁻¹ k l*R k.succ j.succ l.succ i.succ)
    (rb : ∀i j : Ix3,|Ric i.succ j.succ|≤B) :
    ∀a b c d,|R a b c d|≤B+(9*A+7)*S+C := by
  let X (i j : Ix4) := ∑k:Ix3,∑l:Ix3,h⁻¹ k l*R k.succ j l.succ i
  let Y (i j : Ix4) := ∑k:Ix3,R k.succ j k.succ i
  let Q (i j : Ix4) := Ric i j-X i j+Y i j
  have bX (i j : Ix3) : |X i.succ j.succ|≤9*A*S := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤∑_k:Ix3,3*A*S := Finset.sum_le_sum (fun k _=>by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤∑_l:Ix3,A*S := Finset.sum_le_sum (fun l _=>by
            rw [abs_mul]
            exact mul_le_mul (inverse k l) (sp k j l i) (abs_nonneg _) a0)
          _ = _ := by simp;ring)
      _ = _ := by simp;ring
  have bY (i j : Ix3) : |Y i.succ j.succ|≤3*S :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun k _=>sp k j k i)).trans (by simp))
  have bQ (i j : Ix3) : |Q i.succ j.succ|≤B+9*A*S+3*S := by
    unfold Q
    exact ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
      (add_le_add (add_le_add (rb i j) (bX i j)) (bY i j))
  have q (i j : Ix3) : Q i.succ j.succ= -R 0 j.succ 0 i.succ+
      ∑k:Ix3,R k.succ j.succ k.succ i.succ := by
    unfold Q
    have p : Ric i.succ j.succ= -R 0 j.succ 0 i.succ+X i.succ j.succ := rr i j
    rw [p,add_sub_cancel_right]
  intro a b c d
  exact (norm_complete_frame_curvature_budget R Q S C (B+9*A*S+3*S) s0 c0
    (by positivity) swap₁ swap₂ pair sp mix q bQ a b c d).trans_eq (by ring)

theorem norm_actual_all_original_Rm_slots_nonorthogonal
    (G : Cov2) (Jmap : E→F) (h : SpatialCov2) (x : E) (N : F)
    (M : MetricConnectionAt G (Jmap x)) (near : ∀ᶠ y in 𝓝 (Jmap x),MetricConnectionAt G y)
    (hN : chartB G (Jmap x) N N= -1)
    (orth : ∀u,chartB G (Jmap x) N (fderiv ℝ Jmap x u)=0)
    (eh : ∀i k,h x i k=immersionMetric G Jmap x (endUnitAxis i) (endUnitAxis k))
    (inv : IsUnit (h x).det) (S C B A : ℝ) (s0 : 0≤S) (c0 : 0≤C) (b0 : 0≤B) (a0 : 0≤A)
    (inverse : ∀k l,|((h x)⁻¹) k l|≤A)
    (data :
      let e : Ix4→F := Fin.cases N (fun i=>(fderiv ℝ Jmap x) (endUnitAxis i))
      (∀i j k l : Ix3,|normLowerCurvature G (Jmap x) (e i.succ) (e j.succ) (e k.succ) (e l.succ)|≤S) ∧
      (∀i j k : Ix3,|normLowerCurvature G (Jmap x) (e i.succ) (e j.succ) (e k.succ) (e 0)|≤C) ∧
      (∀i j : Ix3,|normFramePullMat (normFrameRows e) (Matrix.of (ricci G (Jmap x))) i.succ j.succ|≤B)) :
    let e : Ix4→F := Fin.cases N (fun i=>(fderiv ℝ Jmap x) (endUnitAxis i))
    ∀a b c d,|normLowerCurvature G (Jmap x) (e a) (e b) (e c) (e d)|≤B+(9*A+7)*S+C := by
  intro e a b c d
  let R (a b c d : Ix4) := normLowerCurvature G (Jmap x) (e a) (e b) (e d) (e c)
  let Ric := normFramePullMat (normFrameRows e) (Matrix.of (ricci G (Jmap x)))
  have first (a b c d : Ix4) : R a b c d= -R b a c d :=
    norm_actual_curvature_antisymm_first G (Jmap x) _ _ _ _
  have second (a b c d : Ix4) : R a b c d= -R a b d c :=
    norm_actual_curvature_antisymm_last M near _ _ _ _
  have swap (a b c d : Ix4) : R a b c d=R c d a b := by
    unfold R
    rw [norm_actual_curvature_exchange_pairs M near (e a) (e b) (e d) (e c),
      norm_actual_curvature_antisymm_first G (Jmap x) (e d) (e c) (e a) (e b),
      norm_actual_curvature_antisymm_last M near (e c) (e d) (e a) (e b),neg_neg]
  have tr (i k : Ix3) : Ric i.succ k.succ= -R 0 k.succ 0 i.succ+
      ∑a:Ix3,∑b:Ix3,((h x)⁻¹) a b*R a.succ k.succ b.succ i.succ :=
    norm_actual_original_Ricci_in_same_cut_frame G Jmap h x N M near hN orth eh inv i.succ k.succ
  exact norm_cut_trace_curvature_solve_normal R Ric (h x) S C B A s0 c0 b0 a0
    first second swap (fun i j k l=>data.1 i j l k) data.2.1 inverse tr data.2.2 a b d c

end
end EMClassification
#print axioms EMClassification.norm_cut_trace_curvature_solve_normal
#print axioms EMClassification.norm_actual_all_original_Rm_slots_nonorthogonal

