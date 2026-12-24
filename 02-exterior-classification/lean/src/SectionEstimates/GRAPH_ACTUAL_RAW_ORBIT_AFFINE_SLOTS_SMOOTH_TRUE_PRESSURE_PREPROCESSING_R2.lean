import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_PRESSURE_ALL_ORDER_COMPACT_CHAIN_R4
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_COMPACT_CHAIN_COMPLEX_FACTORS
import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2

open Set Filter Function Matrix Metric
open scoped Topology Matrix ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Raw affine slots of the same centered physical annulus:
inverse radius, radius-scaled orbit defect, radius-scaled
shift, two Ernst factors, and an independent trial slope. -/
abbrev ActualOuterRawOrbitPressureSlots :=
  ((ℝ × ((Ix3→Ix3→ℝ) × (Ix3→ℝ))) × (ℝ×ℝ)) × (Ix3→ℝ)

def actualOuterRawOrbitWrittenMetric (z : ActualOuterRawOrbitPressureSlots) : Matrix Ix3 Ix3 ℝ :=
  Matrix.of fun i j=>(1:Matrix Ix3 Ix3 ℝ) i j+z.1.1.1*z.1.1.2.1 i j

def actualOuterRawOrbitPressureData (z : ActualOuterRawOrbitPressureSlots) : ActualOuterAnnularPressureData :=
  actualOuterSameNativePressureData (actualOuterRawOrbitWrittenMetric z)
    z.1.2.1 z.1.2.2 z.1.1.2.2 z.2

theorem actualOuter_raw_orbit_pressure_preprocessing_is_smooth_on_true_positive_det_room :
    let Γ := actualOuterRawOrbitWrittenMetric
    let O := {z | 0<(Γ z).det}
    IsOpen O ∧ ContDiffOn ℝ ∞ actualOuterRawOrbitPressureData O := by
  intro Γ O
  have A : ContDiff ℝ ∞ (fun z : ActualOuterRawOrbitPressureSlots=>z.1.1.1) :=
    contDiff_fst.fst.fst
  have Z : ContDiff ℝ ∞ (fun z : ActualOuterRawOrbitPressureSlots=>z.1.1.2.1) :=
    contDiff_fst.fst.snd.fst
  have G (i j : Ix3) : ContDiff ℝ ∞ (fun z=>Γ z i j) := by
    let P : (Ix3→Ix3→ℝ)→L[ℝ](Ix3→ℝ) := ContinuousLinearMap.proj i
    let Q : (Ix3→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj j
    change ContDiff ℝ ∞ (fun z : ActualOuterRawOrbitPressureSlots=>
      (1:Matrix Ix3 Ix3 ℝ) i j+z.1.1.1*(Q.comp P) z.1.1.2.1)
    exact contDiff_const.add (A.mul ((Q.comp P).contDiff.comp Z))
  have dC : ContDiff ℝ ∞ (fun z=>(Γ z).det) := contDiffOn_univ.mp
    (actualMatrix_det_contDiffOn univ Γ (fun i j=>(G i j).contDiffOn))
  have Oo : IsOpen O := isOpen_lt continuous_const dC.continuous
  have invS : ContDiffOn ℝ ∞ (fun z i j=>((Γ z)⁻¹) i j) O := by
    apply contDiffOn_pi.2
    intro i
    apply contDiffOn_pi.2
    intro j
    exact actualMatrix_inverse_coefficient_contDiffOn O Γ (fun i j=>(G i j).contDiffOn)
      (fun z Z=>(show 0<(Γ z).det from Z).ne') i j
  have dS : ContDiffOn ℝ ∞ (fun z=>Real.sqrt (Γ z).det) O :=
    dC.contDiffOn.sqrt (fun z Z=>(show 0<(Γ z).det from Z).ne')
  have eS : ContDiffOn ℝ ∞ (fun z : ActualOuterRawOrbitPressureSlots=>z.1.2) O :=
    contDiff_fst.snd.contDiffOn
  have T : ContDiffOn ℝ ∞ (fun z : ActualOuterRawOrbitPressureSlots=>z.1.1.2.2) O :=
    contDiff_fst.fst.snd.snd.contDiffOn
  exact ⟨Oo,((invS.prodMk dS).prodMk eS).prodMk (T.prodMk contDiff_snd.contDiffOn)⟩

/-- The locally smooth physical pressure, as a function of raw
affine slots, on a compact chamber separated from both
determinant zero and the actual lightlike slope. -/
theorem actualOuter_raw_orbit_pressure_rows_pay_joint_native_jets_on_same_compact_image
    {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R ε : ℝ) (e0 : 0<ε)
    (P : I→E→ActualOuterRawOrbitPressureSlots) (U : Set E) (Uo : IsOpen U)
    (PS : ∀ a,ContDiffOn ℝ ∞ (P a) U)
    (PV : ∀ a x,x∈U→
      let z := P a x
      ‖z‖≤R ∧ (1/2:ℝ)≤(actualOuterRawOrbitWrittenMetric z).det ∧
        ε≤1-actualOuterPressureDataNormSquare (actualOuterRawOrbitPressureData z))
    (D : ℝ) (n : ℕ)
    (DJ : ∀ a x,x∈U→∀ j,1≤j→j≤n→‖iteratedFDeriv ℝ j (P a) x‖≤D^j)
    (i : Ix3) :
    ∃ B>0,∀ a x,x∈U→∀ j≤n,
      ‖iteratedFDeriv ℝ j (actualOuterPressureDataRow i∘actualOuterRawOrbitPressureData∘P a) x‖≤
        j.factorial*B*D^j := by
  let Γ := actualOuterRawOrbitWrittenMetric
  let Q := actualOuterRawOrbitPressureData
  let G := actualOuterPressureDataRow i
  let Pnorm := fun z=>1-actualOuterPressureDataNormSquare (Q z)
  let Ω := {z | 0<(Γ z).det}
  obtain ⟨Ωo,QS⟩ := actualOuter_raw_orbit_pressure_preprocessing_is_smooth_on_true_positive_det_room
  obtain ⟨F,Vo,RS⟩ := actualOuter_parameter_pressure_room_has_true_smooth_rows
  let V := {z | 0<1-actualOuterPressureDataNormSquare z}
  let O := Ω∩Q ⁻¹' V
  have Oo : IsOpen O := QS.continuousOn.isOpen_inter_preimage Ωo Vo
  have GS : ContDiffOn ℝ ∞ (G∘Q) O := (RS i).comp (QS.mono inter_subset_left) (fun _ x=>x.2)
  have ΓS (i j : Ix3) : ContDiff ℝ ∞ (fun z=>Γ z i j) := by
    let L : (Ix3→Ix3→ℝ)→L[ℝ](Ix3→ℝ) := ContinuousLinearMap.proj i
    let K : (Ix3→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj j
    change ContDiff ℝ ∞ (fun z : ActualOuterRawOrbitPressureSlots=>
      (1:Matrix Ix3 Ix3 ℝ) i j+z.1.1.1*(K.comp L) z.1.1.2.1)
    exact contDiff_const.add (contDiff_fst.fst.fst.mul ((K.comp L).contDiff.comp contDiff_fst.fst.snd.fst))
  have detC : Continuous (fun z=>(Γ z).det) :=
    (contDiffOn_univ.mp (actualMatrix_det_contDiffOn univ Γ (fun i j=>(ΓS i j).contDiffOn))).continuous
  let A := closedBall (0:ActualOuterRawOrbitPressureSlots) R∩{z | (1/2:ℝ)≤(Γ z).det}
  have Ac : IsCompact A := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const detC)
  have AZ : A⊆Ω := fun _ z=>(by norm_num : (0:ℝ)<1/2).trans_le z.2
  have Pc : ContinuousOn Pnorm A := continuousOn_const.sub
    (F.continuous.continuousOn.comp (QS.continuousOn.mono AZ) (fun _ _=>mem_univ _))
  let K := A∩{z | ε≤Pnorm z}
  have Kc : IsCompact K := by
    let _ : CompactSpace A := isCompact_iff_compactSpace.mp Ac
    let B : Set A := {z | ε≤Pnorm z.val}
    have bc : Continuous (fun z : A=>Pnorm z.val) := continuousOn_iff_continuous_domRestrict.mp Pc
    have Bc : IsCompact B := (isClosed_le continuous_const bc).isCompact
    have eq : K=(Subtype.val : A→ActualOuterRawOrbitPressureSlots) '' B := by
      ext x
      constructor
      · intro X
        exact ⟨⟨x,X.1⟩,X.2,rfl⟩
      · rintro ⟨z,Z,rfl⟩
        exact ⟨z.property,Z⟩
    rw [eq]
    exact Bc.image continuous_subtype_val
  have KO : K⊆O := fun _ X=>⟨AZ X.1,e0.trans_le X.2⟩
  have PK (a : I) : MapsTo (P a) U K := fun x X=>by
    obtain ⟨N,d,S⟩ := PV a x X
    refine ⟨⟨?_,d⟩,S⟩
    rwa [mem_closedBall,dist_zero_right]
  exact actualOuter_native_compact_parameter_image_pays_true_composite_jets
    P (G∘Q) U O K Uo Oo Kc KO GS PS PK D n DJ

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_raw_orbit_pressure_preprocessing_is_smooth_on_true_positive_det_room
#print axioms EMClassification.Tod4.actualOuter_raw_orbit_pressure_rows_pay_joint_native_jets_on_same_compact_image
