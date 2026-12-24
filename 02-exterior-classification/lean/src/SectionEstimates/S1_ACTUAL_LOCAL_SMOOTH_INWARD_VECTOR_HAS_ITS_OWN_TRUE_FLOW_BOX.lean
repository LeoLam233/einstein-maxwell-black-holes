import TOD4_S1_ACTUAL_TEMPORAL_VERTICAL_JOINT_SMOOTH_FROM_CLOCK_R6
import TOD4_S1_ACTUAL_COMPACT_INWARD_FLOW_ALL_FACES_R3

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- A smooth native field has a genuine jointly smooth launch
germ. A fixed positive clock slice of the actual Volterra family
provides the trajectories; its derivative rescales back to the
same autonomous field, not an independently chosen flow. -/
theorem actualS1_smooth_native_inward_direction_field_owns_its_true_local_flow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    (F : E→E) (FS : ContDiff ℝ ∞ F) (q : E) :
    ∃ (U : Set E) (τ : ℝ) (Φ : E×ℝ→E) (W : Set (E×ℝ)),
      IsOpen U ∧ q∈U ∧ 0<τ ∧
      (∀ x∈U,Φ (x,0)=x) ∧
      (∀ x∈U,∀ t∈Ioo (-τ) τ,HasDerivAt (fun s=>Φ (x,s)) (F (Φ (x,t))) t) ∧
      IsOpen W ∧ (q,0)∈W ∧ W⊆U×ˢIoo (-τ) τ ∧ ContDiffOn ℝ ∞ Φ W := by
  obtain ⟨T,T0,O,Oo,Q,arc,Z,D,_⟩ := actualS1_true_vertical_scaled_fixed_box F FS q
  have C : Continuous (fun s : ℝ=>(s,q)) := continuous_id.prodMk continuous_const
  have A : (fun s : ℝ=>(s,q)) ⁻¹' O∈𝓝 (0:ℝ) :=
    (Oo.preimage C).mem_nhds Q
  obtain ⟨r,r0,K⟩ := Metric.nhds_basis_ball.mem_iff.mp A
  let k := r/2
  have k0 : 0<k := half_pos r0
  have kO : (k,q)∈O := by
    apply K
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos k0]
    exact half_lt_self r0
  let U := (fun x=>(k,x)) ⁻¹' O
  have Uo : IsOpen U := Oo.preimage (continuous_const.prodMk continuous_id)
  have qU : q∈U := kO
  let τ := k*T
  have τ0 : 0<τ := mul_pos k0 T0
  let Φ := fun y : E×ℝ=>arc (k,y.1) (y.2/k)
  have L (x : E) (X : x∈U) : Φ (x,0)=x := by
    change arc (k,x) (0/k)=x
    rw [zero_div]
    exact Z (k,x) X
  have J (x : E) (X : x∈U) (t : ℝ) (Tt : t∈Ioo (-τ) τ) :
      HasDerivAt (fun s=>Φ (x,s)) (F (Φ (x,t))) t := by
    have τeq : τ=k*T := rfl
    have lo : -T≤t/k := by
      apply (le_div_iff₀ k0).mpr
      nlinarith only [Tt.1,τeq]
    have hi : t/k≤T := by
      apply (div_le_iff₀ k0).mpr
      nlinarith only [Tt.2,τeq]
    have A := D (k,x) X (t/k) ⟨lo,hi⟩
    have B : HasDerivAt (fun s : ℝ=>s/k) k⁻¹ t := by
      simpa only [id_eq,one_div] using (hasDerivAt_id t).div_const k
    have C := A.scomp t B
    change HasDerivAt (fun s=>Φ (x,s)) (k⁻¹ • (k • F (Φ (x,t)))) t at C
    rwa [smul_smul,inv_mul_cancel₀ k0.ne',one_smul] at C
  obtain ⟨W,Wo,QW,WR,WS⟩ := actualS1_true_vertical_flow_joint_smooth_from_actual_arcs
    F FS q U Uo qU τ τ0 Φ L J
  exact ⟨U,τ,Φ,W,Uo,qU,τ0,L,J,Wo,QW,WR,WS⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_smooth_native_inward_direction_field_owns_its_true_local_flow
