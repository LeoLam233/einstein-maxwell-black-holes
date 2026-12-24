import TOD2_CORNER_ACTUAL_NORMAL_AFFINE_MULTIPLIER_DERIVATIVE

/-! On one genuine affine horizon box, the connection form
has no affine component and closed contraction with the
generator. Its true pullback to any two labelled cuts
therefore agrees, even when their heights depend on labels. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 760000

variable {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem original_affine_horizon_connection_reads_same_transverse_trace
    (η:(ℝ×Y)→(ℝ×Y)→L[ℝ]ℝ) (X:Set (ℝ×Y)) (o:IsOpen X)
    (Rad:∀x∈X,η x (1,0)=0)
    (D:∀x∈X,∀v:ℝ×Y,DifferentiableAt ℝ (fun y=>η y v) x)
    (K:∀x∈X,∀u:Y,fderiv ℝ (fun y=>η y (0,u)) x (1,0)=
      fderiv ℝ (fun y=>η y (1,0)) x (0,u))
    (y:Y) (a b:ℝ) (ab:a≤b) (u:Y)
    (S:∀s∈Icc a b,(s,y)∈X) (u₀ u₁:ℝ) :
    η (a,y) (u₀,u)=η (b,y) (u₁,u) := by
  let f:=fun t:ℝ=>η (t,y) (0,u)
  have hf(t:ℝ) (T:t∈Icc a b) : HasDerivAt f 0 t := by
    have E : (fun x=>η x (1,0))=ᶠ[𝓝 (t,y)]fun _=>0:=
      (o.eventually_mem (S t T)).mono Rad
    have Z : fderiv ℝ (fun y=>η y (0,u)) (t,y) (1,0)=0 := by
      rw [K _ (S t T) u,E.fderiv_eq,fderiv_const_apply]
      rfl
    have C : HasDerivAt (fun s:ℝ=>(s,y)) ((1:ℝ),(0:Y)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have D₀:= (D _ (S t T) (0,u)).hasFDerivAt.comp_hasDerivAt t C
    exact Z ▸ D₀
  have C : ContinuousOn f (Icc a b) := fun t T=>(hf t T).continuousAt.continuousWithinAt
  have M : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) C
    · rw [interior_Icc]
      exact fun t T=>(hf t ⟨T.1.le,T.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t T
      rw [(hf t ⟨T.1.le,T.2.le⟩).deriv]
  have N : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) C
    · rw [interior_Icc]
      exact fun t T=>(hf t ⟨T.1.le,T.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t T
      rw [(hf t ⟨T.1.le,T.2.le⟩).deriv]
  have A : a∈Icc a b:=⟨le_rfl,ab⟩
  have B : b∈Icc a b:=⟨ab,le_rfl⟩
  have eq : f a=f b:=le_antisymm (M A B ab) (N A B ab)
  have read (t:ℝ) (T:t∈Icc a b) (s:ℝ) : η (t,y) (s,u)=f t := by
    have H : ((s,u):ℝ×Y)=s • ((1:ℝ),(0:Y))+(0,u) := by simp
    rw [H,map_add,map_smul,Rad _ (S t T),smul_zero,zero_add]
  exact (read a A u₀).trans (eq.trans (read b B u₁).symm)

theorem original_actual_ordinary_shifted_cut_invariant_eta_forces_positive_multiplier_locally_constant
    (g:Cov2) (b b' L L':Y→SpaceTimeModel) (a:Y→ℝ) (y u:Y)
    (J:SpaceTimeModel→L[ℝ]SpaceTimeModel) (η:ℝ)
    (aD:DifferentiableAt ℝ a y) (lD:DifferentiableAt ℝ L' y)
    (n:L' y≠0) (norm:J (L y)=a y • L' y)
    (old:normCutPullNabla g b L y u=η • L y)
    (new:normCutPullNabla g b' L' y u=η • L' y)
    (transport:normCutPullNabla g b' (fun z=>a z • L' z) y u=
      J (normCutPullNabla g b L y u)) :
    fderiv ℝ a y u=0 := by
  rw [original_normal_pull_covariant_smul g b' L' a y u aD lD,new,old,map_smul,norm,
    smul_smul,smul_smul,mul_comm η (a y)] at transport
  have hz : (fderiv ℝ a y u) • L' y=0 :=
    add_right_cancel (by simpa only [zero_add] using transport)
  exact (smul_eq_zero.mp hz).resolve_right n

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.original_affine_horizon_connection_reads_same_transverse_trace
#print axioms EMClassification.WedgeEdge.original_actual_ordinary_shifted_cut_invariant_eta_forces_positive_multiplier_locally_constant
