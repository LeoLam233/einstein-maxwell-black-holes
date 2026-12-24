import TOD2_NORM_ACTUAL_SHIFT_TWIST_COEFFICIENT_MAP
import TOD2_NORM_ACTUAL_SIMULTANEOUS_PHASE_COEFFICIENTS

/-! The same unweighted finite (f,b,h) phase determines a
single open set, hence a compact uniform coefficient core.
The center f=0 is allowed for choosing bounds; the physical
height graph continues to use f>0. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4820
set_option maxHeartbeats 4200000

abbrev NormStationaryRawPhase := ℝ×(Fin 3→ℝ)×(Fin 3→Fin 3→ℝ)
def normStationaryRawPhaseMetric (p:NormStationaryRawPhase) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j=>p.2.2 i j

def normStationaryRawSmoothCore (p:NormStationaryRawPhase) : Prop :=
  let b := p.2.1
  let h := normStationaryRawPhaseMetric p
  let r := normActualStationaryGramCoordinates h b
  (h.det≠0) ∧ b 2≠0 ∧ 0<normActualFixedSpatialShiftSquare h b ∧
    0<p.1+(normActualFixedSpatialShiftLength h b)^2 ∧
    0<r.1 ∧ 0<r.2.2 ∧ 0<r.1*r.2.2-r.2.1^2

theorem norm_actual_stationary_shift_square_smooth_on_det
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S:Set E) (h:E→Matrix (Fin 3) (Fin 3) ℝ) (b:E→Fin 3→ℝ)
    (hh:∀i j,ContDiffOn ℝ ∞ (fun x=>h x i j) S) (hb:∀i,ContDiffOn ℝ ∞ (fun x=>b x i) S)
    (hd:∀x∈S,(h x).det≠0) :
    ContDiffOn ℝ ∞ (fun x=>normActualFixedSpatialShiftSquare (h x) (b x)) S := by
  have hi (i j:Fin 3) := actualMatrix_inverse_coefficient_contDiffOn S h hh hd i j
  unfold normActualFixedSpatialShiftSquare normActualFixedSpatialShiftDual dotProduct Matrix.mulVec
  exact norm_actual_contDiffOn_finite_sum S Finset.univ _ (fun i _=>(hb i).mul
    (norm_actual_contDiffOn_finite_sum S Finset.univ _ (fun j _=>(hi i j).mul (hb j))))

private theorem norm_actual_stationary_phase_coordinate_smooth :
    ContDiff ℝ ∞ (fun p:NormStationaryRawPhase=>p.1) ∧
      (∀i,ContDiff ℝ ∞ (fun p:NormStationaryRawPhase=>p.2.1 i)) ∧
      ∀i j,ContDiff ℝ ∞ (fun p:NormStationaryRawPhase=>normStationaryRawPhaseMetric p i j) := by
  refine ⟨contDiff_fst,?_,?_⟩
  · intro i
    let L : (Fin 3→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj i
    exact L.contDiff.comp (contDiff_fst.comp contDiff_snd)
  · intro i j
    let L₁ : (Fin 3→Fin 3→ℝ)→L[ℝ](Fin 3→ℝ) := ContinuousLinearMap.proj i
    let L₂ : (Fin 3→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj j
    exact (L₂.comp L₁).contDiff.comp (contDiff_snd.comp contDiff_snd)

theorem norm_actual_stationary_raw_smooth_core_isOpen :
    IsOpen {p:NormStationaryRawPhase | normStationaryRawSmoothCore p} := by
  let h := normStationaryRawPhaseMetric
  let b := fun p:NormStationaryRawPhase=>p.2.1
  let f := fun p:NormStationaryRawPhase=>p.1
  let S := {p:NormStationaryRawPhase|(h p).det≠0 ∧ b p 2≠0}
  let v := fun p=>normActualFixedSpatialShiftSquare (h p) (b p)
  let r := fun p=>normActualStationaryGramCoordinates (h p) (b p)
  obtain ⟨fs,bs,hs⟩ := norm_actual_stationary_phase_coordinate_smooth
  have dc : Continuous (fun p=>(h p).det) := continuousOn_univ.mp
    (actualMatrix_det_contDiffOn univ h (fun i j=>(hs i j).contDiffOn)).continuousOn
  have Os : IsOpen S := (isOpen_ne_fun dc continuous_const).inter
    (isOpen_ne_fun (bs 2).continuous continuous_const)
  have vc := (norm_actual_stationary_shift_square_smooth_on_det S h b
    (fun i j=>(hs i j).contDiffOn) (fun i=>(bs i).contDiffOn) (fun _ hp=>hp.1)).continuousOn
  have rc := (norm_true_stationary_spatial_gram_coordinates_smooth S h b
    (fun i j=>(hs i j).contDiffOn) (fun i=>(bs i).contDiffOn) (fun _ hp=>hp.2)).continuousOn
  refine isOpen_iff_mem_nhds.mpr (fun p hp=>?_)
  have m : p∈S := ⟨hp.1,hp.2.1⟩
  have sn := Os.mem_nhds m
  have V := (vc p m).continuousAt sn
  have R := (rc p m).continuousAt sn
  have R₁ := continuousAt_fst.comp R
  have R₂ := continuousAt_fst.comp (continuousAt_snd.comp R)
  have R₃ := continuousAt_snd.comp (continuousAt_snd.comp R)
  have Lc : ContinuousAt (fun p=>f p+(normActualFixedSpatialShiftLength (h p) (b p))^2) p :=
    fs.continuous.continuousAt.add (V.sqrt.pow 2)
  have A := V.preimage_mem_nhds (Ioi_mem_nhds hp.2.2.1)
  have B := Lc.preimage_mem_nhds (Ioi_mem_nhds hp.2.2.2.1)
  have C := R₁.preimage_mem_nhds (Ioi_mem_nhds hp.2.2.2.2.1)
  have D := R₃.preimage_mem_nhds (Ioi_mem_nhds hp.2.2.2.2.2.1)
  have E := ((R₁.mul R₃).sub (R₂.pow 2)).preimage_mem_nhds (Ioi_mem_nhds hp.2.2.2.2.2.2)
  filter_upwards [sn,A,B,C,D,E] with q sq aq bq cq dq eq
  exact ⟨sq.1,sq.2,aq,bq,cq,dq,eq⟩

theorem norm_actual_stationary_C_ell_common_raw_smooth_domain :
    let S := {p:NormStationaryRawPhase|normStationaryRawSmoothCore p}
    (∀i j,ContDiffOn ℝ ∞ (fun p=>normActualStationaryCAt p.1 p.2.1 (normStationaryRawPhaseMetric p) i j) S) ∧
    ∀i a z,ContDiffOn ℝ ∞ (fun p=>normActualStationaryEllCoeffAt p.1 p.2.1 (normStationaryRawPhaseMetric p) i a z) S := by
  intro S
  obtain ⟨fs,bs,hs⟩ := norm_actual_stationary_phase_coordinate_smooth
  exact norm_actual_stationary_C_and_ell_coefficients_are_smooth S
    norm_actual_stationary_raw_smooth_core_isOpen _ _ _ fs.contDiffOn (fun i j=>(hs i j).contDiffOn)
    (fun i=>(bs i).contDiffOn) (fun _ q=>q.1) (fun _ q=>q.2.1) (fun _ q=>q.2.2.1)
    (fun _ q=>q.2.2.2.1) (fun _ q=>q.2.2.2.2)

end
end EMClassification
#print axioms EMClassification.norm_actual_stationary_shift_square_smooth_on_det
#print axioms EMClassification.norm_actual_stationary_raw_smooth_core_isOpen
#print axioms EMClassification.norm_actual_stationary_C_ell_common_raw_smooth_domain
