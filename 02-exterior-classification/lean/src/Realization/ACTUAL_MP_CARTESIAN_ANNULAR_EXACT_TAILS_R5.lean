import TOD2_REALIZATION_ACTUAL_MP_CARTESIAN_COMPACT_CO_FINAL_CORE_R4

/-! The strict complement of each original compact core is precisely
the original remote component plus each puncture's true open collar.
Neither polar axes nor the unchosen centers are silently deleted. -/
namespace EMClassification.ConverseGlue
open Set Function Metric
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {I:Type*}

def actualMPAnnularTailAmbient (c:I→SpaceModel) (R d:ℝ) (n:ℕ) : Option I→Set SpaceModel
  | none => {x|R+n<‖x‖}
  | some i => {x|0<dist x (c i) ∧ dist x (c i)<actualMPCoreHoleRadius d n}

def actualMPAnnularTail (c:I→SpaceModel) (R d:ℝ) (n:ℕ) (i:Option I) :
    Set (ActualMPOriginalCartesianPunctures c) :=
  Subtype.val ⁻¹' actualMPAnnularTailAmbient c R d n i

theorem actual_mp_annular_tail_ambient_avoids_all_centres
    (c:I→SpaceModel) (R d:ℝ) (d0:0<d)
    (far:∀j,‖c j‖+d≤R) (sep:∀i j,i≠j→2*d≤dist (c i) (c j))
    (n:ℕ) (i:Option I) :
    ∀x∈actualMPAnnularTailAmbient c R d n i,∀j,x≠c j := by
  classical
  have D : actualMPCoreHoleRadius d n≤d := by
    simpa only [actualMPCoreHoleRadius,div_one,Nat.cast_zero,zero_add] using
      actual_mp_core_hole_radius_antitone d d0.le (Nat.zero_le n)
  rcases i with _|i
  · intro x X j E
    change R+(n:ℝ)<‖x‖ at X
    rw [E] at X
    have n0 : 0≤(n:ℝ) := by positivity
    linarith only [X,far j,d0,n0]
  · intro x X j E
    change 0<dist x (c i) ∧ dist x (c i)<actualMPCoreHoleRadius d n at X
    by_cases H:i=j
    · rw [H,E,dist_self] at X
      exact (lt_irrefl (0:ℝ)) X.1
    · rw [E,dist_comm] at X
      linarith only [X.2,D,sep i j H,d0]

theorem actual_mp_annular_tail_ambient_open
    (c:I→SpaceModel) (R d:ℝ) (n:ℕ) (i:Option I) :
    IsOpen (actualMPAnnularTailAmbient c R d n i) := by
  rcases i with _|i
  · exact isOpen_lt continuous_const continuous_norm
  · exact (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)

theorem actual_mp_annular_tail_cover_and_disjoint
    (c:I→SpaceModel) (R d:ℝ) (d0:0<d)
    (far:∀j,‖c j‖+d≤R) (sep:∀i j,i≠j→2*d≤dist (c i) (c j))
    (n:ℕ) :
    (∀i,actualMPAnnularTail c R d n i⊆(actualMPCartesianAnnularCore c R d n)ᶜ)∧
    (∀x∈(actualMPCartesianAnnularCore c R d n)ᶜ,∃i,x∈actualMPAnnularTail c R d n i)∧
    (∀i j,i≠j→Disjoint (actualMPAnnularTail c R d n i) (actualMPAnnularTail c R d n j)) := by
  classical
  have D : actualMPCoreHoleRadius d n≤d := by
    simpa only [actualMPCoreHoleRadius,div_one,Nat.cast_zero,zero_add] using
      actual_mp_core_hole_radius_antitone d d0.le (Nat.zero_le n)
  refine ⟨?_,?_,?_⟩
  · intro i x X K
    cases i with
    | none => exact (not_lt_of_ge K.1) X
    | some i => exact (not_lt_of_ge (K.2 i)) X.2
  · intro x X
    by_cases H:R+(n:ℝ)<‖x.val‖
    · exact ⟨none,H⟩
    · have J : ¬ ∀i,actualMPCoreHoleRadius d n≤dist x.val (c i) :=
        fun E=>X ⟨le_of_not_gt H,E⟩
      push Not at J
      obtain ⟨i,e⟩:=J
      exact ⟨some i,dist_pos.mpr (x.property i),e⟩
  · intro i j ij
    apply Set.disjoint_left.mpr
    intro x A B
    have P (i:I) (H:dist x.val (c i)<actualMPCoreHoleRadius d n) :
        ‖x.val‖≤R+(n:ℝ) := by
      have T : ‖x.val‖≤dist x.val (c i)+‖c i‖ := by
        simpa only [dist_zero_right] using dist_triangle x.val (c i) (0:SpaceModel)
      have n0 : 0≤(n:ℝ) := by positivity
      linarith only [H,D,T,far i,n0]
    cases i with
    | none =>
      cases j with
      | none => exact ij rfl
      | some j => exact (not_lt_of_ge (P j B.2)) A
    | some i =>
      cases j with
      | none => exact (not_lt_of_ge (P i A.2)) B
      | some j =>
        have h:i≠j := fun E=>ij (congrArg some E)
        have T:=dist_triangle (c i) x.val (c j)
        rw [dist_comm (c i) x.val] at T
        linarith only [A.2,B.2,T,sep i j h,D]

theorem actual_mp_annular_tail_antitone
    (c:I→SpaceModel) (R d:ℝ) (d0:0≤d) (i:Option I) :
    Antitone (fun n=>actualMPAnnularTail c R d n i) := by
  intro n m nm x X
  cases i with
  | none =>
    exact (add_le_add_right (show (n:ℝ)≤(m:ℝ) from Nat.cast_le.mpr nm) R).trans_lt X
  | some i =>
    exact ⟨X.1,X.2.trans_le (actual_mp_core_hole_radius_antitone d d0 nm)⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_mp_annular_tail_ambient_avoids_all_centres
#print axioms EMClassification.ConverseGlue.actual_mp_annular_tail_ambient_open
#print axioms EMClassification.ConverseGlue.actual_mp_annular_tail_cover_and_disjoint
#print axioms EMClassification.ConverseGlue.actual_mp_annular_tail_antitone
