import CHRONOLOGY_PHYSICAL_CHART_BRIDGE_R4
import CHRONOLOGY_ACTUAL_POINT_OPEN_COMBINED_R2
import GEODESIC_ACTUAL_CHART_CONE_R2
import TOD4_TOD5_S1_ACTUAL_ORIGINAL_LABELLED_WEAK_SUPPORT_IS_CLOSED_COMPACT_AND_READS_THE_OLD_CUT_R2

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Manifold Topology ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Both full original horizons, prior to choosing any
ordinary graph coordinates, are achronal for the actual
spacetime chronology used to define them. -/
theorem actualS1_original_chronological_frontiers_are_achronal_in_the_true_metric
    (H : ClassificationInput (M:=M) (S:=S)) :
    (∀ p∈H.HminusClosed,∀ q∈H.HminusClosed,¬Chronological H.g H.timeDirection p q) ∧
    (∀ p∈H.HplusClosed,∀ q∈H.HplusClosed,¬Chronological H.g H.timeDirection p q) := by
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let F := chronoFuture H.g H.timeDirection H.saturatedEnd
  have io (q : M) := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction q
  have fo (p : M) := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction p
  have OP : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨y,Y,X⟩
    exact Filter.mem_of_superset ((io y).mem_nhds X) (fun z Z=>⟨y,Y,Z⟩)
  have OF : IsOpen F := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨y,Y,X⟩
    exact Filter.mem_of_superset ((fo y).mem_nhds X) (fun z Z=>⟨y,Y,Z⟩)
  constructor
  · intro p pH q qH E
    change p∈frontier F at pH
    change q∈frontier F at qH
    rw [frontier,OF.interior_eq] at pH qH
    obtain ⟨x,X,XF⟩ := mem_closure_iff_nhds.mp pH.1 _ ((io q).mem_nhds E)
    obtain ⟨u,U,ux⟩ := XF
    exact qH.2 ⟨u,U,chronological_trans H.g H.timeDirection ux X⟩
  · intro p pH q qH E
    change p∈frontier P at pH
    change q∈frontier P at qH
    rw [frontier,OP.interior_eq] at pH qH
    obtain ⟨x,X,XP⟩ := mem_closure_iff_nhds.mp qH.1 _ ((fo p).mem_nhds E)
    obtain ⟨u,U,xu⟩ := XP
    exact pH.2 ⟨u,U,chronological_trans H.g H.timeDirection X xu⟩

set_option maxHeartbeats 7500000 in
/-- A genuine smooth written parametrization of a piece of
an achronal set has weakly spacelike physical tangents.
A hypothetical timelike tangent provides a short original
timelike piece with both events on the same parametrization.
No smoothness of the entire causal boundary is assumed. -/
theorem actualS1_the_real_smooth_native_face_in_an_achronal_closed_horizon_owns_its_weak_spacelike_tangent
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (F : SpaceModel→SpaceTimeModel) (B : Set SpaceModel) (BO : IsOpen B)
    (FC : ContDiffOn ℝ ∞ F B) (Φ : MapsTo F B (extChartAt STModel p).target)
    (A : Set M) (ach : ∀ x∈A,∀ y∈A,¬Chronological H.g H.timeDirection x y)
    (FA : ∀ x∈B,(extChartAt STModel p).symm (F x)∈A)
    (x : SpaceModel) (X : x∈B) (v : SpaceModel) :
    0≤chartB (coordTensor H.g p) (F x) (fderiv ℝ F x v) (fderiv ℝ F x v) := by
  let e := extChartAt STModel p
  let G := coordTensor H.g p
  let T := writtenTime H.timeDirection p
  let Q := e.target
  have cone : ChartCone G Q T :=
    actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction p Subset.rfl
  have impossible (u : SpaceModel)
      (time : ChartTimelike G T (F x) (fderiv ℝ F x u)) : False := by
    let β := fun s : ℝ=>x+s•u
    let I := β ⁻¹' B
    have bc : Continuous β := continuous_const.add (continuous_id.smul continuous_const)
    have IO : IsOpen I := BO.preimage bc
    have b₀ : β 0=x := by simp [β]
    have zI : 0∈I := show β 0∈B from b₀.symm ▸ X
    let g := F∘β
    let w := fun s=>fderiv ℝ F (β s) u
    have FC₀ : ContinuousOn g I := FC.continuousOn.comp bc.continuousOn (fun _ X=>X)
    have WC : ContinuousOn w I :=
      (((FC.continuousOn_fderiv_of_isOpen BO (by simp)).comp bc.continuousOn (fun _ X=>X))).clm_apply continuousOn_const
    have os : MapsTo g I Q := fun _ Z=>Φ Z
    have metric : ContinuousOn (fun t=>chartB G (g t)) I :=
      (actualChartB_smooth H.g H.g_smooth p).continuousOn.comp FC₀ os
    have OBS : ContinuousOn (fun t=>T (g t)) I := cone.continuous.comp FC₀ os
    let a := fun t=>chartB G (g t) (w t) (w t)
    let b := fun t=>chartB G (g t) (w t) (T (g t))
    have aC : ContinuousOn a I := (metric.clm_apply WC).clm_apply WC
    have bC : ContinuousOn b I := (metric.clm_apply WC).clm_apply OBS
    let U := I∩a ⁻¹' Iio (0:ℝ)∩b ⁻¹' Iio (0:ℝ)
    have uo : IsOpen U := (bC.mono inter_subset_left).isOpen_inter_preimage
      (aC.isOpen_inter_preimage IO isOpen_Iio) isOpen_Iio
    have center : (0:ℝ)∈U := by
      refine ⟨⟨zI,?_⟩,?_⟩
      · change chartB G (F (β 0)) (fderiv ℝ F (β 0) u) (fderiv ℝ F (β 0) u)<0
        rw [b₀]
        exact time.1
      · change chartB G (F (β 0)) (fderiv ℝ F (β 0) u) (T (F (β 0)))<0
        rw [b₀]
        exact time.2
    obtain ⟨r,r₀,rU⟩ := Metric.mem_nhds_iff.mp (uo.mem_nhds center)
    let h := r/2
    let c := fun t : ℝ=>g (h*t)
    let d := fun t : ℝ=>h•w (h*t)
    have h₀ : 0<h := half_pos r₀
    have ht (t : ℝ) (P : t∈Icc (0:ℝ) 1) : h*t∈U := by
      apply rU
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg h₀.le P.1)]
      exact (mul_le_of_le_one_right h₀.le P.2).trans_lt (half_lt_self r₀)
    have cC : ContinuousOn c (Icc (0:ℝ) 1) :=
      FC₀.comp (continuous_const.mul continuous_id).continuousOn (fun t P=>(ht t P).1.1)
    have ct : MapsTo c (Icc (0:ℝ) 1) e.target := fun t P=>os (ht t P).1.1
    have cd (t : ℝ) (P : t∈Ioo (0:ℝ) 1) : HasDerivAt c (d t) t := by
      have tU := ht t (Ioo_subset_Icc_self P)
      have xB : β (h*t)∈B := tU.1.1
      have dβ : HasDerivAt β u (h*t) := by
        simpa only [β,one_smul,id_eq] using
          (((hasDerivAt_id (h*t)).smul_const u).const_add x)
      have dF := ((FC.contDiffAt (BO.mem_nhds xB)).differentiableAt (by simp)).hasFDerivAt
      have dg : HasDerivAt g (w (h*t)) (h*t) := dF.comp_hasDerivAt (h*t) dβ
      have dh : HasDerivAt (fun t : ℝ=>h*t) h t := by
        simpa only [mul_one,id_eq] using ((hasDerivAt_id t).const_mul h)
      simpa only [c,d,Function.comp_def] using dg.scomp t dh
    have cf (t : ℝ) (P : t∈Ioo (0:ℝ) 1) : ChartTimelike G T (c t) (d t) := by
      have tU := ht t (Ioo_subset_Icc_self P)
      have c₁ : chartB G (g (h*t)) (w (h*t)) (w (h*t))<0 := tU.1.2
      have c₂ : chartB G (g (h*t)) (w (h*t)) (T (g (h*t)))<0 := tU.2
      change chartB G (g (h*t)) (h•w (h*t)) (h•w (h*t))<0 ∧
        chartB G (g (h*t)) (h•w (h*t)) (T (g (h*t)))<0
      simp only [map_smul,smul_apply,smul_eq_mul]
      exact ⟨mul_neg_of_pos_of_neg h₀ (mul_neg_of_pos_of_neg h₀ c₁),mul_neg_of_pos_of_neg h₀ c₂⟩
    have piece : TimelikePiece H.g H.timeDirection (e.symm (c 0)) (e.symm (c 1)) :=
      actualTimelikePiece_of_inverseChart H.g H.timeDirection p c d cC ct cd
        (fun t P=>(chartTimelike_iff H.g H.timeDirection p (c t) (ct (Ioo_subset_Icc_self P)) (d t)).mp (cf t P))
    have ca (t : ℝ) (P : t∈Icc (0:ℝ) 1) : e.symm (c t)∈A := FA (β (h*t)) (ht t P).1.1
    exact ach _ (ca 0 ⟨le_rfl,zero_le_one⟩) _
      (ca 1 ⟨zero_le_one,le_rfl⟩) (Relation.TransGen.single piece)
  let j := fderiv ℝ F x v
  by_contra! Bad
  have jj : chartB G (F x) j j<0 := Bad
  have jn : j≠0 := by
    intro J
    rw [J,map_zero] at jj
    exact lt_irrefl _ jj
  have tne := cone.pair_ne_zero (Φ X) jn jj.le (cone.time _ (Φ X))
  rcases lt_or_gt_of_ne tne with L|U
  · exact impossible v ⟨jj,L⟩
  · apply impossible (-v)
    have nv : fderiv ℝ F x (-v)=-j := map_neg _ _
    rw [show ChartTimelike G T (F x) (fderiv ℝ F x (-v)) ↔
      chartB G (F x) (fderiv ℝ F x (-v)) (fderiv ℝ F x (-v))<0∧
        chartB G (F x) (fderiv ℝ F x (-v)) (T (F x))<0 from Iff.rfl,nv]
    simpa only [map_neg,neg_apply,neg_neg,neg_lt_zero] using And.intro jj U

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_chronological_frontiers_are_achronal_in_the_true_metric
#print axioms EMClassification.Tod4.actualS1_the_real_smooth_native_face_in_an_achronal_closed_horizon_owns_its_weak_spacelike_tangent
