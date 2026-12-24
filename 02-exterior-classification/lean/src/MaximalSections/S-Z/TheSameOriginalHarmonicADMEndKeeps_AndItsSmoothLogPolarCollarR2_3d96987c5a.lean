import integration_tod3.RestActualOriginalHarmonicBChart
import integration_tod3.SpinActualSphericalCollarPolarReferenceIsSmoothInBothNativeDirections
import TOD2_REALIZATION_ACTUAL_RESTRICT_OPEN_EXTENSION_SMOOTH_WITH_EXACT_MFDERIV_R2_M1
import C30RSeatSpin.OriginalMarkedHarmonicAndRawFarOrbitsAreCofinalUsingOnlyTheSameStationaryReceipt

namespace EMClassification.Tod4
open Set Filter Function Metric Topology
open Tod3.SpinObstruction Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.C30RSeatSpinStationaryCofinality
open ConverseGlue
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The one outer shell used by the filling is round in the actual
harmonic ADM Cartesian chart of the matched receipt. The radial
coordinate is its actual Euclidean norm. The originally counted
outer tail is used only to prove cofinality, disjointness from
the genuine inner rooms, and compactness of the same truncated
orbit space; it is not interpreted as a round harmonic sphere. -/
theorem c30rTod5_the_same_original_ADM_receipt_produces_one_cofinal_harmonic_cartesian_reader_and_its_own_smooth_log_polar_reader_together
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ)
    (D : RestActualOriginalPhysicalEndReceipt H τ) (rawFloor : ℝ) :
    let Q := OrbitSpace H.flow H.outside
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    letI : Fact (Module.finrank ℝ SpaceModel=2+1) := ⟨finrank_euclideanSpace_fin⟩
    let Raw (r : ℝ) : Set Q := H.actualTailQuotient '' {u:H.FarLabel | r<‖u.val‖}
    ∃ (R B : ℝ) (k : OpenPartialHomeomorph Q SpaceModel)
      (e : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere)),
      D.productRadius≤R ∧ D.cutRadius≤R ∧ R<B ∧ 0<B ∧ k.target={y | R<‖y‖} ∧
      ContMDiffOn CutModel CutModel ∞ k k.source ∧ ContMDiffOn CutModel CutModel ∞ k.symm k.target ∧
      (∀ y∈k.target,(D.product (0,k.symm y)).val=
        restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)) ∧
      e.source={q | q∈k.source∧B<‖k q‖} ∧ e.source⊆Raw rawFloor ∧
      e.target=Ioi (Real.log B)×ˢ(univ : Set ActualEndUnitSphere) ∧
      ContMDiffOn CutModel (RModel.prod (𝓡 2)) ∞ e e.source ∧
      ContMDiffOn (RModel.prod (𝓡 2)) CutModel ∞ e.symm e.target ∧
      (∀ q∈e.source,(e q).1=Real.log ‖k q‖ ∧ (e q).2.val=‖k q‖⁻¹ • k q) ∧
      (∀ w∈e.target,e.symm w=k.symm (Real.exp w.1 • w.2.val) ∧
        (D.product (0,e.symm w)).val=
          restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart
            (restTimeWrittenSlice τ (Real.exp w.1 • w.2.val))) ∧
      ∀ a,Real.log B<a →
        IsClosed {q:Q | q∈e.source ∧ a≤(e q).1} ∧
        ∀ U : Set Q,IsOpen U →
          (∃ r₀,∀ r≥r₀,IsCompact (Raw r∪U)ᶜ) →
          IsCompact ({q:Q | q∈e.source ∧ a<(e q).1}∪U)ᶜ := by
  classical
  let Q := OrbitSpace H.flow H.outside
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  letI : Fact (Module.finrank ℝ SpaceModel=2+1) := ⟨finrank_euclideanSpace_fin⟩
  let Raw (r : ℝ) : Set Q := H.actualTailQuotient '' {u:H.FarLabel | r<‖u.val‖}
  obtain ⟨R₀,rR₀,k₀,K₀,kS₀,kI₀,cut₀⟩ := rest_mass_actual_original_harmonic_B_has_smooth_cofinal_chart H τ D
  let R := max R₀ D.cutRadius
  let U₀ : Set SpaceModel := {y | R<‖y‖}
  have U₀o : IsOpen U₀ := isOpen_lt continuous_const continuous_norm
  let k : OpenPartialHomeomorph Q SpaceModel := (k₀.symm.restrOpen U₀ U₀o).symm
  have rR : D.productRadius≤R := rR₀.trans (le_max_left _ _)
  have rD : D.cutRadius≤R := le_max_right _ _
  have KT : k.target={y | R<‖y‖} := by
    ext y
    change (y∈k₀.target∧y∈U₀) ↔ R<‖y‖
    rw [K₀]
    exact ⟨fun Y=>Y.2,fun Y=>⟨(le_max_left _ _).trans_lt Y,Y⟩⟩
  have kS : ContMDiffOn CutModel CutModel ∞ k k.source :=
    kS₀.mono (fun _ Y=>Y.1)
  have kI : ContMDiffOn CutModel CutModel ∞ k.symm k.target :=
    kI₀.mono (fun _ Y=>Y.1)
  have cut (y : SpaceModel) (Y : y∈k.target) :
      (D.product (0,k.symm y)).val=
        restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y) :=
    cut₀ y Y.1
  obtain ⟨far,T,TR,cl,back⟩ :=
    actual_the_same_marked_harmonic_inverse_and_the_true_raw_far_orbit_agree_cofinally_in_both_directions H D k R rR KT cut
  obtain ⟨b,rb⟩ := far rawFloor
  let B := max 1 (max T b)+1
  have step : max 1 (max T b)<B := lt_add_one _
  have bp : 0<B := zero_lt_one.trans ((le_max_left _ _).trans_lt step)
  have BT : T<B := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt step
  have BR : R<B := TR.trans_lt BT
  have Bb : b<B := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt step
  let P := actualSpinPuncturedOpen
  let V₀ := actualSpinHeightOpen 0
  let θ : ActualEndUnitSphere×V₀≃ₜP := actualSpinSphericalPolarAnnulus 0
  obtain ⟨y₀,hy₀⟩ := (actualFarSpatialTail_pathConnected B bp.le).nonempty
  have yp : B<‖y₀‖ := hy₀
  have nz₀ : y₀≠0 := by
    intro q
    rw [q,norm_zero] at yp
    exact bp.not_gt yp
  let p₀ : P := ⟨y₀,nz₀⟩
  let E := originalActualExtendOpenSubtype P p₀
  obtain ⟨ER,ES,_⟩ := original_actual_extend_open_subtype_value_and_derivative (I:=CutModel) P p₀
  obtain ⟨_,Θ,θR⟩ := actual_spin_reference_polar_diffeomorphism_has_true_smooth_forward_and_inverse 0
  let U : Set Q := {q | q∈k.source ∧ B<‖k q‖}
  let V : Set (ℝ×ActualEndUnitSphere) := Ioi (Real.log B)×ˢuniv
  have Uo : IsOpen U := k.continuousOn.norm.isOpen_inter_preimage k.open_source isOpen_Ioi
  let z (q : Q) := θ.symm (E (k q))
  let f (q : Q) : ℝ×ActualEndUnitSphere := (Real.log (z q).2.val,(z q).1)
  let h (w : ℝ×ActualEndUnitSphere) : SpaceModel := Real.exp w.1 • w.2.val
  let g := (k.symm : SpaceModel→Q) ∘ h
  have normh (w : ℝ×ActualEndUnitSphere) : ‖h w‖=Real.exp w.1 := by
    have θn : ‖w.2.val‖=1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using w.2.property
    rw [show h w=Real.exp w.1 • w.2.val from rfl,norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le,θn,mul_one]
  have knz (q : Q) (qU : q∈U) : k q≠0 := by
    intro az
    have t : B<‖k q‖ := qU.2
    rw [az,norm_zero] at t
    exact bp.not_gt t
  have reader (q : Q) (qU : q∈U) :
      (f q).1=Real.log ‖k q‖ ∧ (f q).2.val=‖k q‖⁻¹ • k q := by
    let p : P := ⟨k q,knz q qU⟩
    have x : E (k q)=p := ER p
    have eq : z q=θ.symm p := congrArg θ.symm x
    have A := θR p
    exact ⟨congrArg Real.log ((congrArg (fun u : ActualEndUnitSphere×V₀=>u.2.val) eq).trans (by simpa only [add_zero] using A.2)),
      (congrArg (fun u : ActualEndUnitSphere×V₀=>u.1.val) eq).trans A.1⟩
  have zs : ContMDiffOn CutModel ((𝓡 2).prod RModel) ∞ z U :=
    Θ.comp_contMDiffOn (ES.comp (kS.mono (fun _ Y=>Y.1)) (fun q Y=>knz q Y))
  have rS : ContMDiffOn CutModel RModel ∞ (fun q:Q=>(z q).2.val) U :=
    (contMDiff_subtype_val (I:=RModel) (U:=V₀)).comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn zs)
  have lS : ContMDiffOn CutModel RModel ∞ (fun q:Q=>Real.log (z q).2.val) U := by
    intro q Y
    have t : (z q).2.val≠0 := ne_of_gt (z q).2.property
    exact (((Real.contDiffAt_log (n:=∞)).mpr t).contMDiffAt.comp q (rS.contMDiffAt (Uo.mem_nhds Y))).contMDiffWithinAt
  have fs : ContMDiffOn CutModel (RModel.prod (𝓡 2)) ∞ f U :=
    lS.prodMk (contMDiff_fst.comp_contMDiffOn zs)
  have angle : ContMDiff (RModel.prod (𝓡 2)) CutModel ∞ (fun w:ℝ×ActualEndUnitSphere=>w.2.val) :=
    (contMDiff_coe_sphere : ContMDiff (𝓡 2) CutModel ∞ (Subtype.val : ActualEndUnitSphere→SpaceModel)).comp contMDiff_snd
  have hs : ContMDiff (RModel.prod (𝓡 2)) CutModel ∞ h :=
    (Real.contDiff_exp.contMDiff.comp contMDiff_fst).smul angle
  have lower (w : ℝ×ActualEndUnitSphere) (W : w∈V) : B<‖h w‖ := by
    rw [normh]
    exact (Real.log_lt_iff_lt_exp bp).mp W.1
  have into (w : ℝ×ActualEndUnitSphere) (W : w∈V) : h w∈k.target := by
    rw [KT]
    exact BR.trans (lower w W)
  have gs : ContMDiffOn (RModel.prod (𝓡 2)) CutModel ∞ g V :=
    kI.comp hs.contMDiffOn (fun w W=>into w W)
  have gU (w : ℝ×ActualEndUnitSphere) (W : w∈V) : g w∈U :=
    ⟨k.map_target (into w W),by change B<‖k (k.symm (h w))‖; rw [k.right_inv (into w W)]; exact lower w W⟩
  have fV (q : Q) (Qq : q∈U) : f q∈V := by
    refine ⟨?_,mem_univ _⟩
    rw [(reader q Qq).1]
    exact Real.log_lt_log bp Qq.2
  have gf (q : Q) (Qq : q∈U) : g (f q)=q := by
    have r : 0<‖k q‖ := bp.trans Qq.2
    have scale : h (f q)=k q := by
      change Real.exp (f q).1 • (f q).2.val=k q
      rw [(reader q Qq).1,(reader q Qq).2,Real.exp_log r,smul_smul,mul_inv_cancel₀ r.ne',one_smul]
    change k.symm (h (f q))=q
    rw [scale,k.left_inv Qq.1]
  have fg (w : ℝ×ActualEndUnitSphere) (W : w∈V) : f (g w)=w := by
    have M : k (g w)=h w := k.right_inv (into w W)
    have K := reader (g w) (gU w W)
    apply Prod.ext
    · rw [K.1,M,normh,Real.log_exp]
    · apply Subtype.ext
      rw [K.2,M,normh]
      change (Real.exp w.1)⁻¹ • (Real.exp w.1 • w.2.val)=w.2.val
      rw [smul_smul,inv_mul_cancel₀ (Real.exp_pos _).ne',one_smul]
  let e : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere) :=
    { toFun := f,invFun := g,source := U,target := V
      map_source' := fV,map_target' := gU,left_inv' := gf,right_inv' := fg
      open_source := Uo,open_target := isOpen_Ioi.prod isOpen_univ
      continuousOn_toFun := fs.continuousOn,continuousOn_invFun := gs.continuousOn }
  refine ⟨R,B,k,e,rR,rD,BR,bp,KT,kS,kI,cut,rfl,?_,rfl,fs,gs,reader,?_,?_⟩
  · intro q qU
    obtain ⟨_,u,r,e⟩ := rb (k q) (Bb.trans (show B<‖k q‖ from qU.2))
    exact ⟨u,r,e.symm.trans (k.left_inv qU.1)⟩
  · intro w W
    exact ⟨rfl,cut (h w) (into w W)⟩
  · intro a Ba
    have Bx : B<Real.exp a := (Real.log_lt_iff_lt_exp bp).mp Ba
    have eq : {q:Q | q∈e.source∧a≤(e q).1}={q | q∈k.source∧Real.exp a≤‖k q‖} := by
      ext q
      constructor
      · intro Z
        have L : a≤Real.log ‖k q‖ := by
          rw [←(reader q Z.1).1]
          exact Z.2
        exact ⟨Z.1.1,(Real.le_log_iff_exp_le (bp.trans Z.1.2)).mp L⟩
      · intro Z
        have Y : q∈U := ⟨Z.1,Bx.trans_le Z.2⟩
        refine ⟨Y,?_⟩
        change a≤(f q).1
        rw [(reader q Y).1]
        exact (Real.le_log_iff_exp_le (bp.trans Y.2)).mpr Z.2
    have TB : T<Real.exp a := BT.trans Bx
    refine ⟨eq.symm ▸ cl _ TB,?_⟩
    intro W Wo K
    obtain ⟨r₀,K₀⟩ := K
    obtain ⟨r,_,cover⟩ := back _ TB
    let c := max r r₀
    let Deep : Set Q := {q | q∈e.source ∧ a<(e q).1}
    have deepO : IsOpen Deep := e.continuousOn.fst.isOpen_inter_preimage e.open_source isOpen_Ioi
    apply (K₀ c (le_max_right _ _)).of_isClosed_subset (deepO.union Wo).isClosed_compl
    apply compl_subset_compl.mpr
    refine union_subset_union ?_ (fun _ h=>h)
    rintro q ⟨u,uc,rfl⟩
    obtain ⟨C,L⟩ := cover u ((le_max_left _ _).trans_lt uc)
    have Y : H.actualTailQuotient u∈U := ⟨C,Bx.trans L⟩
    refine ⟨Y,?_⟩
    change a<(f (H.actualTailQuotient u)).1
    rw [(reader _ Y).1,←Real.log_exp a]
    exact Real.log_lt_log (Real.exp_pos _) L

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_original_ADM_receipt_produces_one_cofinal_harmonic_cartesian_reader_and_its_own_smooth_log_polar_reader_together