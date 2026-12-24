import TOD2_REALIZATION_ACTUAL_MP_PUNCTURE_BALL_PRECONNECTED_R2

/-! In the actual Euclidean cut with the finitely many original centres
removed, the closed annular core with a simultaneous hole at each of
those same centres is compact and cofinal in all compact subsets. -/
namespace EMClassification.ConverseGlue
open Set Function Metric Topology
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev ActualMPOriginalCartesianPunctures {I:Type*} (c:I→SpaceModel) :=
  {x:SpaceModel // ∀i,x≠c i}

def actualMPCoreHoleRadius (d:ℝ) (n:ℕ) : ℝ := d/((n:ℝ)+1)

theorem actual_mp_core_hole_radius_positive (d:ℝ) (d0:0<d) (n:ℕ) :
    0<actualMPCoreHoleRadius d n := div_pos d0 (by positivity)

theorem actual_mp_core_hole_radius_antitone (d:ℝ) (d0:0≤d) :
    Antitone (actualMPCoreHoleRadius d) := by
  intro n m nm
  apply div_le_div_of_nonneg_left d0 (by positivity)
  exact add_le_add_left (show (n:ℝ)≤(m:ℝ) from Nat.cast_le.mpr nm) 1

def actualMPCartesianAnnularCore {I:Type*} (c:I→SpaceModel) (R d:ℝ) (n:ℕ) :
    Set (ActualMPOriginalCartesianPunctures c) :=
  {x | ‖x.val‖≤R+n ∧ ∀i,actualMPCoreHoleRadius d n≤dist x.val (c i)}

theorem actual_mp_Cartesian_annular_core_is_compact {I:Type*}
    (c:I→SpaceModel) (R d:ℝ) (d0:0<d) (n:ℕ) :
    IsCompact (actualMPCartesianAnnularCore c R d n) := by
  let F : Set SpaceModel := {x|‖x‖≤R+n ∧ ∀i,actualMPCoreHoleRadius d n≤dist x (c i)}
  let v : ActualMPOriginalCartesianPunctures c→SpaceModel := Subtype.val
  have eq : v '' (actualMPCartesianAnnularCore c R d n)=F := by
    ext x
    constructor
    · rintro ⟨y,Y,rfl⟩
      exact Y
    · intro X
      have A : ∀i,x≠c i := by
        intro i E
        have B := X.2 i
        rw [E,dist_self] at B
        exact (not_le_of_gt (actual_mp_core_hole_radius_positive d d0 n)) B
      exact ⟨⟨x,A⟩,X,rfl⟩
  have cl : IsClosed F := by
    have ze : F = {x:SpaceModel|‖x‖≤R+n} ∩ ⋂i, {x:SpaceModel|actualMPCoreHoleRadius d n≤dist x (c i)} := by
      ext x
      simp only [F,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    rw [ze]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter (fun i=>isClosed_le continuous_const (continuous_id.dist continuous_const)))
  have sub : F⊆closedBall (0:SpaceModel) (R+n) := by
    intro x X
    simpa only [mem_closedBall,dist_zero_right] using X.1
  have V : Topology.IsEmbedding v := ⟨⟨rfl⟩,Subtype.val_injective⟩
  exact V.isCompact_iff.mpr
    (eq.symm ▸ (isCompact_closedBall (0:SpaceModel) (R+n)).of_isClosed_subset cl sub)

theorem actual_mp_Cartesian_annular_core_monotone {I:Type*}
    (c:I→SpaceModel) (R d:ℝ) (d0:0≤d) : Monotone (actualMPCartesianAnnularCore c R d) := by
  intro n m nm x X
  exact ⟨X.1.trans (add_le_add_right (show (n:ℝ)≤(m:ℝ) from Nat.cast_le.mpr nm) R),
    fun i=>(actual_mp_core_hole_radius_antitone d d0 nm).trans (X.2 i)⟩

theorem actual_mp_Cartesian_annular_core_is_cofinal {I:Type*} [Fintype I]
    (c:I→SpaceModel) (R d:ℝ)
    (V:Set (ActualMPOriginalCartesianPunctures c)) (K:IsCompact V) :
    ∃n:ℕ,V⊆actualMPCartesianAnnularCore c R d n := by
  classical
  let f : ActualMPOriginalCartesianPunctures c→ℝ := fun x=>‖x.val‖
  let g : I→ActualMPOriginalCartesianPunctures c→ℝ := fun i x=>d/dist x.val (c i)
  have gC (i:I) : Continuous (g i) :=
    continuous_const.div (continuous_subtype_val.dist continuous_const)
      (fun x=>dist_ne_zero.mpr (x.property i))
  have fC : Continuous f:=continuous_norm.comp continuous_subtype_val
  obtain ⟨B,b⟩:=K.bddAbove_image fC.continuousOn
  have ns (i:I) : ∃N:ℕ,∀x∈V,g i x≤(N:ℝ) := by
    obtain ⟨C,h⟩:=K.bddAbove_image (gC i).continuousOn
    obtain ⟨m,hm⟩:=exists_nat_gt C
    exact ⟨m,fun x X=>(h (mem_image_of_mem (g i) X)).trans hm.le⟩
  choose m M using ns
  obtain ⟨l,L⟩:=exists_nat_gt (B-R)
  let n:=max l (Finset.univ.sup m)
  have ln : l≤n := le_max_left _ _
  refine ⟨n,fun x X=>⟨?_,?_⟩⟩
  · have A := b (mem_image_of_mem f X)
    have B₀ : (l:ℝ)≤(n:ℝ) := Nat.cast_le.mpr ln
    change ‖x.val‖≤R+(n:ℝ)
    change ‖x.val‖≤B at A
    linarith only [A,B₀,L]
  · intro i
    have C : m i≤n := (Finset.le_sup (f:=m) (Finset.mem_univ i)).trans (le_max_right _ _)
    have E : d/dist x.val (c i)≤(n:ℝ)+1 :=
      (M i x X).trans ((Nat.cast_le.mpr C).trans (by linarith))
    have D:=dist_pos.mpr (x.property i)
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).mpr
    rw [mul_comm]
    exact (div_le_iff₀ D).mp E

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_mp_Cartesian_annular_core_is_compact
#print axioms EMClassification.ConverseGlue.actual_mp_Cartesian_annular_core_monotone
#print axioms EMClassification.ConverseGlue.actual_mp_Cartesian_annular_core_is_cofinal
