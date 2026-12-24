import C30RSeatSpin.OriginalPhysicalTheLiteralHarmonicCartesianRestrictionIsTheSameMatchedLogRoomUsedByTheOldMassBook

/-! Recover the complete target, inverse and physical time-zero events
of the very same harmonic logarithmic collar of the solved old book.
The saved matched receipt has its source and its true forward radius
and angle. The harmonic Cartesian right inverse supplies every point
of the asserted target. No choice of a second end chart is used. -/
namespace EMClassification.Tod4
open Set Function Metric Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_already_selected_harmonic_ADM_log_chart_has_exactly_its_full_logarithmic_sphere_and_its_own_literal_physical_zero_time_inverse
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    (k : OpenPartialHomeomorph Q SpaceModel) (e : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (b : ℝ) (bp : 0<b)
    (native : C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains D k e b)
    (forward : ∀q∈e.source,(e q).1=Real.log ‖k q‖ ∧ (e q).2.val=‖k q‖⁻¹ • k q) :
    e.target=Ioi (Real.log b)×ˢ(univ:Set ActualEndUnitSphere) ∧
    ∀z∈e.target,
      e.symm z=k.symm (Real.exp z.1 • z.2.val) ∧
      (D.product (0,e.symm z)).val=
        restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart
          (restTimeWrittenSlice τ (Real.exp z.1 • z.2.val)) := by
  obtain ⟨r,rb,_,_,kt,es,_,_,cut⟩ := native
  let V : Set (ℝ×ActualEndUnitSphere) := Ioi (Real.log b)×ˢuniv
  let y (z : ℝ×ActualEndUnitSphere) : SpaceModel := Real.exp z.1 • z.2.val
  have ny (z : ℝ×ActualEndUnitSphere) : ‖y z‖=Real.exp z.1 := by
    have n : ‖z.2.val‖=1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using z.2.property
    rw [show y z=Real.exp z.1 • z.2.val from rfl,norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le,n,mul_one]
  have br (z : ℝ×ActualEndUnitSphere) (hz : z∈V) : b<‖y z‖ := by
    rw [ny]
    exact (Real.log_lt_iff_lt_exp bp).mp hz.1
  have inK (z : ℝ×ActualEndUnitSphere) (hz : z∈V) : y z∈k.target := by
    rw [kt]
    exact rb.trans (br z hz)
  have inE (z : ℝ×ActualEndUnitSphere) (hz : z∈V) : k.symm (y z)∈e.source := by
    rw [es]
    exact ⟨k.map_target (inK z hz),by simpa only [k.right_inv (inK z hz)] using br z hz⟩
  have equal (z : ℝ×ActualEndUnitSphere) (hz : z∈V) : e (k.symm (y z))=z := by
    have m : k (k.symm (y z))=y z := k.right_inv (inK z hz)
    have h := forward (k.symm (y z)) (inE z hz)
    apply Prod.ext
    · rw [h.1,m,ny,Real.log_exp]
    · apply Subtype.ext
      rw [h.2,m,ny]
      change (Real.exp z.1)⁻¹ • (Real.exp z.1 • z.2.val)=z.2.val
      rw [smul_smul,inv_mul_cancel₀ (Real.exp_pos _).ne',one_smul]
  have target : e.target=V := by
    ext z
    constructor
    · intro hz
      let q:=e.symm z
      have qe : q∈e.source := e.map_target hz
      have qr : b<‖k q‖ := ((show q∈{q|q∈k.source∧b<‖k q‖} from es ▸ qe)).2
      have zz : z.1=Real.log ‖k q‖ :=
        (congrArg Prod.fst (e.right_inv hz)).symm.trans (forward q qe).1
      exact ⟨zz.symm ▸ Real.log_lt_log bp qr,mem_univ _⟩
    · intro hz
      exact equal z hz ▸ e.map_source (inE z hz)
  refine ⟨target,?_⟩
  intro z hz
  have zz : z∈V := target ▸ hz
  have back : e.symm z=k.symm (y z) := by
    calc
      _=e.symm (e (k.symm (y z))) := congrArg e.symm (equal z zz).symm
      _=_ := e.left_inv (inE z zz)
  exact ⟨back,by rw [back]; exact cut (y z) (inK z zz)⟩

#print axioms the_already_selected_harmonic_ADM_log_chart_has_exactly_its_full_logarithmic_sphere_and_its_own_literal_physical_zero_time_inverse
end
end EMClassification.Tod4
