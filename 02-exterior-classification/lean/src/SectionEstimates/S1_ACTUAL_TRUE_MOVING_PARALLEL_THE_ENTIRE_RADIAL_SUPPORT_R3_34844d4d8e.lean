import TOD4_S1_ACTUAL_TEMPORAL_REAL_SHORT_CLOCK_PARALLEL_WINDOW_R2

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- One short clock along the original arc preserves the same
open displaced-velocity room for every tangent in its compact
radial support. The actual primary velocity moves with time;
it is not silently replaced by its initial constant. -/
theorem actualS1_same_moving_unit_clock_preserves_every_supported_parallel_launch
    (x v : ℝ→SpaceTimeModel) (P : ℝ→SpaceTimeModel→L[ℝ]SpaceTimeModel)
    (r : ℝ) (r0 : 0<r)
    (xc : ContinuousOn x (Icc (0:ℝ) r)) (vc : ContinuousOn v (Icc (0:ℝ) r))
    (pc : ContinuousOn P (Icc (0:ℝ) r))
    (K : Set SpaceTimeModel) (Kc : IsCompact K)
    (U : Set (GeodesicState×SpaceTimeModel)) (Uo : IsOpen U)
    (H : ∀ u∈K,((x 0,v 0),P 0 u)∈U) :
    ∃ b>0,b≤r ∧ ∀ t∈Icc (0:ℝ) b,∀ u∈K,((x t,v t),P t u)∈U := by
  let T := Icc (0:ℝ) r
  let z : T := ⟨0,le_rfl,r0.le⟩
  let h : T×SpaceTimeModel→GeodesicState×SpaceTimeModel :=
    fun s=>((x s.1,v s.1),P s.1 s.2)
  have Xc : Continuous (fun q : T=>x q) := continuousOn_iff_continuous_domRestrict.mp xc
  have Vc : Continuous (fun q : T=>v q) := continuousOn_iff_continuous_domRestrict.mp vc
  have Pc : Continuous (fun q : T=>P q) := continuousOn_iff_continuous_domRestrict.mp pc
  have hc : Continuous h := (((Xc.comp continuous_fst).prodMk (Vc.comp continuous_fst)).prodMk
    ((Pc.comp continuous_fst).clm_apply continuous_snd))
  have K' : ({z}:Set T)×ˢK⊆h ⁻¹' U := by
    rintro ⟨t,u⟩ ⟨A,B⟩
    have E : t=z := mem_singleton_iff.mp A
    subst t
    exact H u B
  obtain ⟨J,W,Jo,_,zJ,KW,JW⟩ := generalized_tube_lemma isCompact_singleton Kc (Uo.preimage hc) K'
  obtain ⟨δ,δ0,E⟩ := Metric.mem_nhds_iff.mp (Jo.mem_nhds (zJ (mem_singleton _)))
  let b := min (δ/2) r
  refine ⟨b,lt_min (half_pos δ0) r0,min_le_right _ _,?_⟩
  intro t Tt u U'
  have Tt' : t∈T := ⟨Tt.1,Tt.2.trans (min_le_right _ _)⟩
  have tJ : (⟨t,Tt'⟩ : T)∈J := by
    apply E
    change dist t 0<δ
    rw [Real.dist_eq,sub_zero,abs_of_nonneg Tt.1]
    exact (Tt.2.trans (min_le_left _ _)).trans_lt (half_lt_self δ0)
  have Wz : ((⟨t,Tt'⟩ : T),u)∈J×ˢW := ⟨tJ,KW U'⟩
  exact JW Wz

/-- The displaced-phase condition of a given smooth auxiliary IVP
is genuinely open jointly in true initial base, velocity and
displacement. This is the open condition used above, including the
actual receiving wider cone and its strict speed floor. -/
theorem actualS1_actual_displaced_phase_in_any_open_receiving_room_is_jointly_open
    {G : Cov2} {O : Set SpaceTimeModel} {q : SpaceTimeModel}
    (A : ActualChartIVP G O q) (Oo : IsOpen O)
    (GC : ContinuousOn (chartGamma G) O) (ES : ContDiffOn ℝ 1 A.exp A.domain)
    (R : Set GeodesicState) (Ro : IsOpen R) :
    IsOpen {z : GeodesicState×SpaceTimeModel |
      z.1.1∈O ∧ (z.1.1,z.2)∈A.domain ∧ actualS1TemporalExpDisplacedPhase G A.exp z∈R} := by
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
  have E : {z : GeodesicState×SpaceTimeModel |
      z.1.1∈O ∧ (z.1.1,z.2)∈A.domain ∧ actualS1TemporalExpDisplacedPhase G A.exp z∈R} =
      D∩(actualS1TemporalExpDisplacedPhase G A.exp) ⁻¹' R := by
    ext z
    exact ⟨fun H=>⟨⟨H.1,H.2.1⟩,H.2.2⟩,fun H=>⟨H.1.1,H.1.2,H.2⟩⟩
  rw [E]
  exact DR.isOpen_inter_preimage Do Ro

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_moving_unit_clock_preserves_every_supported_parallel_launch
#print axioms EMClassification.Tod4.actualS1_actual_displaced_phase_in_any_open_receiving_room_is_jointly_open
