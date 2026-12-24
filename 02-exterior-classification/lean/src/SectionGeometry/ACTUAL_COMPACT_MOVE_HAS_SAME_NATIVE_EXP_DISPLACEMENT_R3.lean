import TOD4_S1_ACTUAL_TEMPORAL_EXP_KERNEL_TRUE_CHANGE_OF_VARIABLES_R5

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- A small genuine smooth motion of a compact original box
is represented by a single smooth original auxiliary Exp
displacement, with literal zero section at time zero. -/
theorem actualS1_compact_native_move_has_smooth_same_Exp_displacement
    (K : Set SpaceTimeModel) (Kc : IsCompact K)
    (W : Set (SpaceTimeModel×ℝ)) (Wo : IsOpen W)
    (Φ : SpaceTimeModel×ℝ→SpaceTimeModel) (Φs : ContDiffOn ℝ ∞ Φ W)
    (launch : ∀ x∈K,(x,0)∈W ∧ Φ (x,0)=x)
    (e : OpenPartialHomeomorph GeodesicState GeodesicState)
    (Exp : GeodesicState→SpaceTimeModel) (E : ∀ z,e z=(z.1,Exp z))
    (eS : ContDiffOn ℝ ∞ e.symm e.target)
    (zero : ∀ x∈K,(x,0)∈e.source ∧ Exp (x,0)=x) :
    ∃ U : Set (SpaceTimeModel×ℝ),IsOpen U ∧ U⊆W ∧
      ∃ ε>0, (∀ x∈K,∀ t∈Icc (-ε) ε,(x,t)∈U) ∧
      ∃ V : SpaceTimeModel×ℝ→SpaceTimeModel,ContDiffOn ℝ ∞ V U ∧
      (∀ x∈K,V (x,0)=0) ∧
      ∀ q∈U,(q.1,V q)∈e.source ∧ Exp (q.1,V q)=Φ q := by
  let p : SpaceTimeModel×ℝ→GeodesicState := fun q=>(q.1,Φ q)
  let U := W∩p ⁻¹' e.target
  let V : SpaceTimeModel×ℝ→SpaceTimeModel := fun q=>actualS1ExpKernelBack e q.1 (Φ q)
  have PS : ContDiffOn ℝ ∞ p W := contDiff_fst.contDiffOn.prodMk Φs
  have Uo : IsOpen U := PS.continuousOn.isOpen_inter_preimage Wo e.open_target
  have IN : K×ˢ({(0:ℝ)} : Set ℝ)⊆U := by
    rintro ⟨x,t⟩ ⟨X,T⟩
    have z : t=0 := mem_singleton_iff.mp T
    subst t
    obtain ⟨W0,Φ0⟩ := launch x X
    obtain ⟨e0,E0⟩ := zero x X
    refine ⟨W0,?_⟩
    change (x,Φ (x,0))∈e.target
    rw [Φ0]
    have Z : e (x,0)=(x,x) := (E (x,0)).trans (congrArg (Prod.mk x) E0)
    rw [←Z]
    exact e.map_source e0
  obtain ⟨L,R,_,Ro,KL,RZ,LR⟩ := generalized_tube_lemma Kc isCompact_singleton Uo IN
  obtain ⟨ε,ε0,ER⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ro.mem_nhds (RZ (mem_singleton _)))
  refine ⟨U,Uo,inter_subset_left,ε,ε0,?_ ,V,?_ ,?_ ,?_ ⟩
  · intro x X t T
    have Q : t∈closedBall (0:ℝ) ε := by rwa [mem_closedBall,Real.dist_eq,sub_zero,abs_le]
    exact LR ⟨KL X,ER Q⟩
  · exact contDiff_snd.contDiffOn.comp
      (eS.comp (PS.mono inter_subset_left) inter_subset_right) (mapsTo_univ _ _)
  · intro x X
    let q : GeodesicState := (x,0)
    have r : e q=(x,Φ (x,0)) := by rw [E,(zero x X).2,(launch x X).2]
    change (e.symm (x,Φ (x,0))).2=0
    rw [←r,e.left_inv (zero x X).1]
  · intro q Q
    have A := actualS1_exp_kernel_same_inverse_reads_actual_parameter e Exp E q.1 (Φ q) Q.2
    refine ⟨?_,A.2⟩
    change (q.1,actualS1ExpKernelBack e q.1 (Φ q))∈e.source
    rw [←A.1]
    exact e.symm.map_source Q.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_compact_native_move_has_smooth_same_Exp_displacement