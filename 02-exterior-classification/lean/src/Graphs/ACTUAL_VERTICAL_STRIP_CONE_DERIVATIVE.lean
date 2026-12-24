import TOD4_GRAPH_ACTUAL_COMMON_TIMELIKE_VERTICAL_STRIP_R2
import TOD4_GRAPH_TIMELIKE_HEIGHT_BOUND_R3

/-! The local boxes in C30R can have nonstationary verticals.
A common written future timelike cone gives the two required
monotonicities by differentiation along the actual straight
chart curves, hence a uniform Lipschitz graph of the original
stationary defining function. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actualGraph_vertical_strip_from_same_written_cone
    (F : ℝ×E→ℝ) (x₀ : E) (t₀ R B : ℝ) (L : NNReal)
    (hR : 0<R) (hB : 0<B) (fit : 3*(L:ℝ)*R<B) (anchor : F (t₀,x₀)=0)
    (D : ∀ q∈Icc (t₀-B) (t₀+B) ×ˢ ball x₀ R,DifferentiableAt ℝ F q)
    (V : ∀ q∈Icc (t₀-B) (t₀+B) ×ˢ ball x₀ R,0<fderiv ℝ F q (1,0))
    (C : ∀ q∈Icc (t₀-B) (t₀+B) ×ˢ ball x₀ R,∀ w : E,
      0≤fderiv ℝ F q ((L:ℝ)*‖w‖,w)) :
    ∃ u : E→ℝ,LipschitzOnWith L u (ball x₀ R) ∧ u x₀=t₀ ∧
      (∀ x∈ball x₀ R,F (u x,x)=0 ∧ |u x-t₀|≤(L:ℝ)*dist x x₀) ∧
      ∀ x∈ball x₀ R,∀ t∈Icc (t₀-B) (t₀+B),F (t,x)=0→t=u x := by
  let I := Icc (t₀-B) (t₀+B)
  let O := ball x₀ R
  let U := I ×ˢ O
  have cv : Convex ℝ U := (convex_Icc _ _).prod (convex_ball _ _)
  let Q := fun t x=>F (t,x)
  have hD (x : E) (hx : x∈O) (t : ℝ) (ht : t∈I) :
      HasDerivAt (fun s=>Q s x) (fderiv ℝ F (t,x) (1,0)) t := by
    have W : HasDerivAt (fun s : ℝ=>(s,x)) (1,0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (D (t,x) ⟨ht,hx⟩).hasFDerivAt.comp_hasDerivAt t W
  have c (x : E) (hx : x∈O) : ContinuousOn (fun s=>Q s x) I :=
    fun t ht=>(hD x hx t ht).continuousAt.continuousWithinAt
  have mono (x : E) (hx : x∈O) : StrictMonoOn (fun s=>Q s x) I := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (c x hx)
    intro t ht
    have hI : t∈I := interior_subset ht
    rw [(hD x hx t hI).deriv]
    exact V (t,x) ⟨hI,hx⟩
  have tilt (x : E) (hx : x∈O) (y : E) (hy : y∈O) (t : ℝ) (ht : t∈I)
      (hs : t+(L:ℝ)*dist x y∈I) :
      Q t x≤Q (t+(L:ℝ)*dist x y) y := by
    let P : ℝ×E := (t,x)
    let R' : ℝ×E := (t+(L:ℝ)*dist x y,y)
    let γ := fun s : ℝ=>P+s • (R'-P)
    have pU : P∈U := ⟨ht,hx⟩
    have rU : R'∈U := ⟨hs,hy⟩
    have inc (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : γ s∈U := by
      have Z := cv pU rU (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
      have e : γ s=(1-s) • P+s • R' := by
        unfold γ
        module
      rwa [←e] at Z
    have drv (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
        HasDerivAt (F∘γ) (fderiv ℝ F (γ s) (R'-P)) s := by
      have γd : HasDerivAt γ (R'-P) s := by
        unfold γ
        simpa only [one_smul,id_eq] using ((hasDerivAt_id s).smul_const (R'-P)).const_add P
      exact (D (γ s) (inc s hs)).hasFDerivAt.comp_hasDerivAt s γd
    have Rread : R'-P=((L:ℝ)*‖y-x‖,y-x) := by
      apply Prod.ext
      · change t+(L:ℝ)*dist x y-t=(L:ℝ)*‖y-x‖
        rw [dist_comm x y,dist_eq_norm]
        ring
      · rfl
    have hm : MonotoneOn (F∘γ) (Icc (0:ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun s hs=>(drv s hs).continuousAt.continuousWithinAt)
      · intro s hs
        exact (drv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(drv s (interior_subset hs)).deriv,Rread]
        exact C (γ s) (inc s (interior_subset hs)) (y-x)
    have e0 : γ 0=P := by simp [γ]
    have e1 : γ 1=R' := by simp [γ]
    have p := hm (by norm_num : (0:ℝ)∈Icc 0 1) (by norm_num : (1:ℝ)∈Icc 0 1) zero_le_one
    simpa only [Function.comp_apply,e0,e1,P,R',Q] using p
  exact actualGraph_common_vertical_graph_from_tilted_monotonicity Q x₀ t₀ R B L hR hB fit anchor c mono tilt

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_vertical_strip_from_same_written_cone
