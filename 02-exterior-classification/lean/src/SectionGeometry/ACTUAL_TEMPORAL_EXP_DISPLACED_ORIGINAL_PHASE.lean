import TOD4_S1_ACTUAL_TEMPORAL_EXP_WHOLE_ZERO_SECTION
import TOD4_S1_ACTUAL_TEMPORAL_COMPACT_ZERO_SECTION_TUBE
import TOD4_S1_ACTUAL_TEMPORAL_TRUE_LINEAR_PARALLEL_ARC

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The actual displaced-arc velocity includes the derivative of
the parallel transported vector, with its true connection sign. -/
def actualS1TemporalExpDisplacedPhase (g : Cov2) (E : GeodesicState→SpaceTimeModel)
    (z : GeodesicState×SpaceTimeModel) : GeodesicState :=
  let x := z.1.1
  let w := z.1.2
  let v := z.2
  (E (x,v),fderiv ℝ E (x,v) (w,-chartGamma g x w v))

theorem actualS1_exp_displaced_phase_true_arc_derivative
    (g : Cov2) (E : GeodesicState→SpaceTimeModel)
    (x v : ℝ→SpaceTimeModel) (t : ℝ) (w : SpaceTimeModel)
    (xd : HasDerivAt x w t) (vd : HasDerivAt v (-chartGamma g (x t) w (v t)) t)
    (D : DifferentiableAt ℝ E (x t,v t)) :
    HasDerivAt (fun s=>E (x s,v s))
      (actualS1TemporalExpDisplacedPhase g E ((x t,w),v t)).2 t :=
  D.hasFDerivAt.comp_hasDerivAt t (xd.prodMk vd)

theorem actualS1_exp_displaced_phase_reads_same_at_zero_section
    {G : Cov2} {O : Set SpaceTimeModel} {q : SpaceTimeModel}
    (A : ActualChartIVP G O q) (S : RegularSpray G O) (z : GeodesicState)
    (Z : (z.1,0)∈A.domain) :
    actualS1TemporalExpDisplacedPhase G A.exp (z,0)=z := by
  apply Prod.ext
  · exact actualS1_auxiliary_exp_fixes_whole_native_zero_section A S z.1 Z
  · simpa only [actualS1TemporalExpDisplacedPhase,map_zero,neg_zero] using
      actualS1_auxiliary_exp_horizontal_derivative_is_identity_on_zero_section A S z.1 Z z.2

/-- One genuine compact set of original auxiliary-unit states has
a common displacement width on which the real Exp velocity stays
inside any prescribed open cone/positive-speed phase region. -/
theorem actualS1_exp_displacement_has_uniform_wider_phase
    {G : Cov2} {O : Set SpaceTimeModel} {q : SpaceTimeModel}
    (A : ActualChartIVP G O q) (S : RegularSpray G O) (Oo : IsOpen O)
    (GC : ContinuousOn (chartGamma G) O)
    (ES : ContDiffOn ℝ 1 A.exp A.domain)
    (K : Set GeodesicState) (Kc : IsCompact K)
    (R : Set GeodesicState) (Ro : IsOpen R) (KR : K⊆R)
    (KO : ∀ z∈K,z.1∈O ∧ (z.1,0)∈A.domain) :
    ∃ ε>0,∀ z∈K,∀ v : SpaceTimeModel,‖v‖≤ε→
      (z.1,v)∈A.domain ∧ actualS1TemporalExpDisplacedPhase G A.exp (z,v)∈R := by
  let X : GeodesicState×SpaceTimeModel→SpaceTimeModel := fun z=>z.1.1
  let W : GeodesicState×SpaceTimeModel→SpaceTimeModel := fun z=>z.1.2
  let V : GeodesicState×SpaceTimeModel→SpaceTimeModel := Prod.snd
  let P : GeodesicState×SpaceTimeModel→GeodesicState := fun z=>(X z,V z)
  have XC : Continuous X := continuous_fst.comp continuous_fst
  have WC : Continuous W := continuous_snd.comp continuous_fst
  have PC : Continuous P := XC.prodMk continuous_snd
  let D := X ⁻¹' O ∩ P ⁻¹' A.domain
  have Do : IsOpen D := (Oo.preimage XC).inter (A.domain_open.preimage PC)
  have dE : ContinuousOn (fderiv ℝ A.exp) A.domain :=
    (ES.fderiv_of_isOpen A.domain_open (m:=0) (by norm_num)).continuousOn
  have DX : MapsTo X D O := fun _ z=>z.1
  have DP : MapsTo P D A.domain := fun _ z=>z.2
  have KC : ContinuousOn (fun z=> -chartGamma G (X z) (W z) (V z)) D :=
    (((GC.comp XC.continuousOn DX).clm_apply WC.continuousOn).clm_apply continuous_snd.continuousOn).neg
  have DR : ContinuousOn (actualS1TemporalExpDisplacedPhase G A.exp) D := by
    exact (ES.continuousOn.comp PC.continuousOn DP).prodMk
      ((dE.comp PC.continuousOn DP).clm_apply (WC.continuousOn.prodMk KC))
  let B := D∩(actualS1TemporalExpDisplacedPhase G A.exp) ⁻¹' R
  have Bo : IsOpen B := DR.isOpen_inter_preimage Do Ro
  have KZ : ∀ z∈K,(z,(0:SpaceTimeModel))∈B := by
    intro z Z
    refine ⟨⟨(KO z Z).1,(KO z Z).2⟩,?_⟩
    change actualS1TemporalExpDisplacedPhase G A.exp (z,0)∈R
    rw [actualS1_exp_displaced_phase_reads_same_at_zero_section A S z (KO z Z).2]
    exact KR Z
  obtain ⟨ε,ε0,U⟩ := actualS1_native_compact_zero_section_has_uniform_open_tube K Kc B Bo KZ
  exact ⟨ε,ε0,fun z Z v V=>⟨(U z Z v V).1.2,(U z Z v V).2⟩⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_exp_displaced_phase_true_arc_derivative
#print axioms EMClassification.Tod4.actualS1_exp_displaced_phase_reads_same_at_zero_section
#print axioms EMClassification.Tod4.actualS1_exp_displacement_has_uniform_wider_phase