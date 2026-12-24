import TOD4_S1_ACTUAL_INWARD_FLOW_CANNOT_RETURN_TO_FACE_R2
import TOD4_S1_ACTUAL_TEMPORAL_VERTICAL_TRUE_SMOOTH_ROOM_R5

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- In the actual local thickening, a true inward field for all
incident faces pushes the whole compact closed piece into the
chosen wedge simultaneously and uniformly. The faces not incident
at a point need not satisfy any direction condition there. -/
theorem actualS1_compact_physical_inward_flow_enters_all_native_faces
    {I : Type*} [Finite I]
    (K O : Set SpaceTimeModel) (Kc : IsCompact K) (Oo : IsOpen O) (KO : K⊆O)
    (d : I→SpaceTimeModel→ℝ) (dS : ∀ i,ContDiffOn ℝ 1 (d i) O)
    (N : ∀ i x,x∈K→0≤d i x)
    (V : SpaceTimeModel→SpaceTimeModel) (Vc : ContinuousOn V O)
    (inward : ∀ i x,x∈K→d i x=0→0<fderiv ℝ (d i) x (V x))
    (W : Set (SpaceTimeModel×ℝ)) (Wo : IsOpen W)
    (Φ : SpaceTimeModel×ℝ→SpaceTimeModel) (ΦC : ContinuousOn Φ W)
    (launch : ∀ x∈K,(x,0)∈W ∧ Φ (x,0)=x)
    (jet : ∀ q∈W,HasDerivAt (fun t=>Φ (q.1,t)) (V (Φ q)) q.2) :
    ∃ ε>0,∀ x∈K,∀ t∈Ioc (0:ℝ) ε,
      (x,t)∈W ∧ Φ (x,t)∈O ∧ ∀ i,0<d i (Φ (x,t)) := by
  let W' := W∩Φ ⁻¹' O
  have W'o : IsOpen W' := ΦC.isOpen_inter_preimage Wo Oo
  have W0 : K×ˢ({(0:ℝ)} : Set ℝ)⊆W' := by
    rintro ⟨x,t⟩ ⟨X,T⟩
    have e : t=0 := mem_singleton_iff.mp T
    subst t
    have L := launch x X
    refine ⟨L.1,?_⟩
    change Φ (x,0)∈O
    rw [L.2]
    exact KO X
  let B i := fun q=>d i (Φ q)
  let J i := fun q=>fderiv ℝ (d i) (Φ q) (V (Φ q))
  have ΦC' := ΦC.mono (show W'⊆W from inter_subset_left)
  have BD (i : I) : ContinuousOn (B i) W' := (dS i).continuousOn.comp ΦC' inter_subset_right
  have JD (i : I) : ContinuousOn (J i) W' := by
    have c := ((dS i).fderiv_of_isOpen Oo (m:=0) (by norm_num)).continuousOn
    exact (c.comp ΦC' inter_subset_right).clm_apply (Vc.comp ΦC' inter_subset_right)
  let good i := W'∩({q | 0<B i q} ∪ {q | 0<J i q})
  have goodo (i : I) : IsOpen (good i) := by
    have a := (BD i).isOpen_inter_preimage W'o (isOpen_Ioi : IsOpen (Ioi (0:ℝ)))
    have b := (JD i).isOpen_inter_preimage W'o (isOpen_Ioi : IsOpen (Ioi (0:ℝ)))
    change IsOpen (W'∩(B i ⁻¹' Ioi 0 ∪ J i ⁻¹' Ioi 0))
    rw [inter_union_distrib_left]
    exact a.union b
  have good0 (i : I) : K×ˢ({(0:ℝ)} : Set ℝ)⊆good i := by
    rintro ⟨x,t⟩ ⟨X,T⟩
    have e : t=0 := mem_singleton_iff.mp T
    subst t
    refine ⟨W0 ⟨X,mem_singleton _⟩,?_⟩
    rcases lt_or_eq_of_le (N i x X) with G|Z
    · exact Or.inl (by change 0<d i (Φ (x,0)); rwa [(launch x X).2])
    · exact Or.inr (by change 0<fderiv ℝ (d i) (Φ (x,0)) (V (Φ (x,0)))
                       rw [(launch x X).2]
                       exact inward i x X Z.symm)
  have tube (Y : Set (SpaceTimeModel×ℝ)) (Yo : IsOpen Y)
      (Y0 : K×ˢ({(0:ℝ)} : Set ℝ)⊆Y) : ∀ᶠ t in 𝓝 (0:ℝ),∀ x∈K,(x,t)∈Y := by
    obtain ⟨B,C,_,Co,KB,ZC,J⟩ := generalized_tube_lemma Kc isCompact_singleton Yo Y0
    filter_upwards [Co.eventually_mem (ZC (mem_singleton _))] with t T
    exact fun x X=>J ⟨KB X,T⟩
  have G : ∀ᶠ t in 𝓝 (0:ℝ),∀ i,∀ x∈K,(x,t)∈good i :=
    eventually_all.mpr (fun i=>tube (good i) (goodo i) (good0 i))
  obtain ⟨ε,ε0,P⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((tube W' W'o W0).and G)
  have cover (t : ℝ) (T : t∈Icc (0:ℝ) ε) (x : SpaceTimeModel) (X : x∈K) :
      (x,t)∈W' ∧ ∀ i,(x,t)∈good i := by
    have Z : t∈closedBall (0:ℝ) ε := by
      rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg T.1]
      exact T.2
    exact ⟨(P Z).1 x X,fun i=>(P Z).2 i x X⟩
  refine ⟨ε,ε0,fun x X t T=>?_⟩
  have A := cover t ⟨T.1.le,T.2⟩ x X
  refine ⟨A.1.1,A.1.2,fun i=>?_⟩
  let f := fun t=>d i (Φ (x,t))
  have D : ContinuousOn f (Icc (0:ℝ) ε) :=
    (BD i).comp ((continuous_const.prodMk continuous_id).continuousOn)
      (fun s S=>(cover s S x X).1)
  have f0 : 0≤f 0 := by change 0≤d i (Φ (x,0)); rw [(launch x X).2]; exact N i x X
  refine actualS1_same_inward_flow_strict_face_sign f ε ε0 D f0 (fun s S NS=>?_) t T
  have M := cover s S x X
  rcases (M.2 i).2 with E|J'
  · exact (NS.not_gt E).elim
  · have Sd := ((dS i).contDiffAt (Oo.mem_nhds M.1.2)).differentiableAt one_ne_zero
    exact ⟨J i (x,s),J',Sd.hasFDerivAt.comp_hasDerivAt s (jet (x,s) M.1.1)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_compact_physical_inward_flow_enters_all_native_faces