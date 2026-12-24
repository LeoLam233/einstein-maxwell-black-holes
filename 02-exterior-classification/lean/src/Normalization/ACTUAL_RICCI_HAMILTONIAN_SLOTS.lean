import TOD2_NORM_PHYSICAL_FRAME_TRACE_R5

/-! Three geometric contractions in the original physical frame.
Extract them once; re-expanding the full curvature operator during
Hamiltonian arithmetic is neither mathematically needed nor cheap. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 3750

def normActualHamiltonianCurvature (G : Cov2) (x : SpaceTimeModel)
    (e : Ix4→SpaceTimeModel) (a b c d : Ix4) : ℝ :=
  normLowerCurvature G x (e a) (e b) (e d) (e c)

def normActualHamiltonianRicci (G : Cov2) (x : SpaceTimeModel)
    (e : Ix4→SpaceTimeModel) : FrameMat :=
  normFramePullMat (normFrameRows e) (Matrix.of (ricci G x))

theorem norm_actual_hamiltonian_ricci_diagonal {G : Cov2} {x : SpaceTimeModel}
    (M : MetricConnectionAt G x) (near : ∀ᶠ y in 𝓝 x,MetricConnectionAt G y)
    (e : Ix4→SpaceTimeModel) (ortho : ∀a b,chartB G x (e a) (e b)=normDFrame a b)
    (i : Ix4) :
    normActualHamiltonianRicci G x e i i= -normActualHamiltonianCurvature G x e 0 i 0 i+
      ∑j:Ix3,normActualHamiltonianCurvature G x e j.succ i j.succ i := by
  unfold normActualHamiltonianRicci
  rw [norm_actual_frame_ricci_trace M near e ortho,Fin.sum_univ_succ]
  simp [normActualHamiltonianCurvature,normFrameSign,Fin.succ_ne_zero]

theorem norm_actual_hamiltonian_curvature_0000 (G : Cov2) (x : SpaceTimeModel)
    (e : Ix4→SpaceTimeModel) : normActualHamiltonianCurvature G x e 0 0 0 0=0 := by
  have h := norm_actual_curvature_antisymm_first G x (e 0) (e 0) (e 0) (e 0)
  unfold normActualHamiltonianCurvature
  linarith only [h]

theorem norm_actual_hamiltonian_curvature_exchange {G : Cov2} {x : SpaceTimeModel}
    (M : MetricConnectionAt G x) (near : ∀ᶠ y in 𝓝 x,MetricConnectionAt G y)
    (e : Ix4→SpaceTimeModel) (i : Ix3) :
    normActualHamiltonianCurvature G x e i.succ 0 i.succ 0=
      normActualHamiltonianCurvature G x e 0 i.succ 0 i.succ :=
  norm_actual_curvature_exchange_pairs M near _ _ _ _

end
end EMClassification
#print axioms EMClassification.norm_actual_hamiltonian_ricci_diagonal
#print axioms EMClassification.norm_actual_hamiltonian_curvature_0000
#print axioms EMClassification.norm_actual_hamiltonian_curvature_exchange
