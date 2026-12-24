import C30RTod5TheSameRegisteredHorizontalMaxwellFieldPaysBothActualSignedOuterAsymptoticsAtEveryOrder
import C30RTod5TheSameBareOriginalHarmonicEndPaysItsUnitPhaseNormalizedErnstAndMaxwellPotentialsAtAllOrdersR4
import C30RTod5TheSameTrueHorizontalGraphPaysTheOriginalTwoOuterMetricPricesAndItsLiteralRadialLogarithmicPriceR3
import _native_ldh_flux_15.C30RSeatFluxTheOneFinalPhysicalGraphPaysAllNativeOuterDiracInputs

namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory Metric
open Tod3.RestHarmonic Tod3.RestNewton Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux Tod3.PairedGeometry
open Tod3.SpinEnd Tod3.Recovery Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform
open Tod3.C30RSeatFlux EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => OrbitSpace H.flow H.outside
local notation "E" => SpaceModel
local notation "SS" => C30RTod5TrueWeightedScalar
local notation "SV" => C30RTod5TrueWeightedVector

theorem c30rTod5_the_same_original_uncut_horizontal_section_and_its_actual_Gauss_book_pay_both_signed_Maxwell_outerdata_rows_in_the_literal_harmonic_chart
    (D:RestActualOriginalPhysicalEndReceipt H τ)(mp:0<D.sameADMMass)
    (σ:Q→H.actualOutsideOpen)(sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas Q)(a:Q)(θ:ℝ)
    {t Rb:Q→ℝ}{Ef Zf:RestActualSpatialDivergenceField C}
    (G:ActualUnreflectedPhysicalPairedGeometry t Rb Ef Zf)(K:Q→M3)(η:(x:M)→TVec x)
    (book:∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q))
    (R₀:ℝ)(k:OpenPartialHomeomorph Q E)(mark:JointOriginalHarmonicMark H D R₀ k)
    (view:C.chart a=k ∨ C.chart a=knActualReflectedPhysicalOrbitChart k)
    (cut:∀y∈k.target,(D.product (0,k.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (vInf SPre RPre APre:ℝ)(Ap:0≤APre)(nPre:ℕ):
    letI:=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let met:=Tod3.Recovery.knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let N:=fun q=> -met (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q))
    let u:=fun y=>(D.a⁻¹)⁻¹*(D.product.symm (σ (k.symm y))).1-vInf
    let A:=D.A.toPhysicalChart
    let Z:=restTimeWrittenSlice τ
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let Er:=fun y=>A.ernst ψ (Z y)
    let Λ:=fun y=>Real.sqrt (-A.metric (Z y) 0 0/Complex.normSq (actualWeakErnstU Er y))
    let β:=fun y=>restActualPhysicalOrbitShift A.metric (Z y)
    let W:=fun y i=>(-A.metric (Z y) 0 0)/((1-(-A.metric (Z y) 0 0))*Λ y)*
      (normCutSpatialPartial u y i+β y i)
    let h:=originalSelectedHarmonicMetric C k
    ContMDiff CutModel STModel ∞ σ →
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target) →
    (∀p z,z∈(C.chart p).target→∀i j,C.metric p z i j=C.metric p z j i) →
    (∀p z,z∈(C.chart p).target→∀x:Tangent,x≠0→0<spinPhysicalQuadratic (C.metric p z) x) →
    (∀p,met (κ p) (η (κ p)) (η (κ p))= -1) →
    (∀p,∀v:TangentSpace CutModel p,met (κ p) (η (κ p)) (mfderiv CutModel STModel κ p v)=0) →
    (∀p,0<N p) → (∀p,(G.S p).n=N p) →
    ContDiffOn ℝ ∞ u (restActualExteriorOpen SPre) →
    RestActualExteriorFirstJetRate u (1/2:ℝ) →
    (∀y:E,RPre<‖y‖→|graphCoreLaplacian u y|≤APre*((1+Real.log ‖y‖)^nPre*‖y‖^(-(7/2):ℝ)) ∧
      ∀i j:Ix3,|actualGraphAxisDerivative j (graphDir (endUnitAxis i) u) y|≤APre*‖y‖^(-(5/2:ℝ)+1/24)) →
    (∀i,actualOuterAllCartesianWeightedRates (fun x=>W x i) 2 actualOuterLogWeight) →
    ∃ (U:E≃L[ℝ]E), (∀x:E,‖U x‖=‖x‖) ∧
      (∀q∈k.source,C.chart a q=U (k q)) ∧
      ∃ R≥R₀,1≤R ∧
      (∀i j,actualOuterAllCartesianWeightedRates
        (fun y=>‖y‖^2*h y i j-D.sameADMMass^2*(1:SpinRealMatrix) i j) 1 c30rTod5TruePhysicalLogSquareWeight) ∧
      (∀i j,actualOuterAllCartesianWeightedRates
        (fun y=>(Λ y)^2*h y i j-(1:SpinRealMatrix) i j) 2 c30rTod5TruePhysicalLogSquareWeight) ∧
      (∀i:Ix3,actualOuterAllCartesianWeightedRates
        (fun y=>graphDir (endUnitAxis i) (fun z=>Real.log (Λ z)) y-
          graphDir (endUnitAxis i) (fun z=>Real.log ‖z‖) y) 2 c30rTod5TruePhysicalLogSquareWeight) ∧
      ∀s:ℝ,SV R 2 2 (fun y=>
        (actualSpinCoframe (h y) *ᵥ (U.symm (Ef.vector a (U y))).ofLp)-
        (s/2) • (actualSpinCoframe (h y) *ᵥ (U.symm (Zf.vector a (U y))).ofLp)-
        actualNativeFrameD h (fun z=>Real.log (Λ z)) y):=by
  letI:=H.actualOrbitChartedSpace
  intro κ met N u A Z ψ Er Λ β W h ss ce ci hs hp unit orth np nslot us uj src W2
  let q:=fun x=>k.symm x
  let Γ:=fun x=>restActualPhysicalOrbitMetric A.metric (Z x)
  let phase:=Complex.mk (Real.cos θ) (Real.sin θ)
  let Φ:=fun x=>phase*A.complexPotential (Z x)
  have phase1:Complex.normSq phase=1:=by
    simpa [phase,Complex.normSq_apply,pow_two] using Real.cos_sq_add_sin_sq θ
  obtain ⟨U,eps,hand,coords,iso,sub,read,physicalMetric⟩:=
    actual_own_ADM_spin_observer_in_either_hodge_hand_uses_the_same_physical_gram_from_the_literal_harmonic_chart_by_one_radius_preserving_sign
      G k a view hs hp
  let En:=fun y=>actualSpinCoframe (h y) *ᵥ (U.symm (Ef.vector a (U y))).ofLp
  let Zn:=fun y=>actualSpinCoframe (h y) *ᵥ (U.symm (Zf.vector a (U y))).ofLp
  obtain ⟨Rpot,Rpot0,Rpot1,ac,jc,L0,P1,B0,A1,J1,Ls,pot⟩:=
    c30rTod5_the_same_bare_original_ADM_potentials_pay_their_full_true_unit_phase_rows_and_their_own_optical_square
      D mp phase phase1
  obtain ⟨Rgram,Rgram0,Rgram1,metric,cyl,clock,_,_,_⟩:=
    c30rTod5_the_same_final_original_graph_pays_both_physical_outer_Gram_errors_and_the_actual_radial_logarithmic_error
      D mp σ sec C θ G.S K G.fE G.X G.db G.b η book R₀ k mark cut vInf SPre ss ce ci hs hp unit orth np nslot us W2
  obtain ⟨Rrank,Rrank0,rank⟩:=
    c30rTod5_the_actual_one_original_harmonic_metric_has_the_exact_rank_one_graph_read_with_the_same_cartesian_height
      D mp σ sec C θ G.S K G.fE G.X G.db G.b η book R₀ k mark cut vInf ss ce ci hs hp unit orth np nslot
  obtain ⟨_,Rjet,_,Ajet,_,vjet⟩:=
    the_actual_final_maximal_heights_own_Newton_profile_pays_its_real_optical_covector_in_both_ADM_radius_units
      H D mp σ sec mark cut vInf SPre RPre APre Ap nPre ss us uj src
  obtain ⟨Rcoef,_,_,_,_,_,sc,tc,_⟩:=
    c30rTod5_the_same_unscaled_adm_fields_pay_their_true_four_weighted_annular_coefficients_and_positive_floors D mp
  let Rold:=max D.cutRadius D.productRadius
  let C₀:=max Rpot Rgram
  let C₁:=max Rrank (max Rjet (max SPre Rcoef))
  let R:=max C₀ C₁
  let O:=restActualExteriorOpen R
  have c0:C₀≤R:=le_max_left _ _
  have c1:C₁≤R:=le_max_right _ _
  have rP:Rpot≤R:=(le_max_left _ _).trans c0
  have rg:Rgram≤R:=(le_max_right _ _).trans c0
  have rr:Rrank≤R:=(le_max_left _ _).trans c1
  have rb:max Rjet (max SPre Rcoef)≤R:=(le_max_right _ _).trans c1
  have rj:Rjet≤R:=(le_max_left _ _).trans rb
  have rs:SPre≤R:=(le_max_left _ _).trans ((le_max_right _ _).trans rb)
  have rc:Rcoef≤R:=(le_max_right _ _).trans ((le_max_right _ _).trans rb)
  have r0:R₀≤R:=Rgram0.trans rg
  have r1:1≤R:=Rgram1.trans rg
  have inK(x:E)(hx:R<‖x‖):x∈k.target:=by rw [mark.1];exact r0.trans_lt hx
  have inA:MapsTo U O (C.chart a).target:=by
    intro x hx
    have hy:=inK x hx
    have xU:(C.chart a) (q x)=U x:=by rw [read _ (k.map_target hy),k.right_inv hy]
    exact xU ▸ (C.chart a).map_source (sub (k.map_target hy))
  have hc(i j:Ix3):ContDiffOn ℝ ∞ (fun x=>h x i j) O:=by
    have c:ContDiffOn ℝ ∞ (fun x=>(Λ x)^2*h x i j) O:=(metric i j).1.mono (fun _ hx=>rg.trans_lt hx)
    have l:ContDiffOn ℝ ∞ Λ O:=Ls.mono (fun _ hx=>rP.trans_lt hx)
    refine (c.div (l.pow 2) (fun x hx=>pow_ne_zero 2 (pot x (rP.trans_lt hx)).2.1.ne')).congr
      (fun x hx=>?_ )
    change h x i j=(Λ x)^2*h x i j/(Λ x)^2
    have nz:(Λ x)^2≠0:=pow_ne_zero 2 (pot x (rP.trans_lt hx)).2.1.ne'
    exact ((div_eq_iff nz).2 (mul_comm _ _)).symm
  have receive(x:E)(hx:R<‖x‖):
      ((∀i j,h x i j=h x j i) ∧ (∀v:V3,v≠0→0<spinPhysicalQuadratic (h x) v)) ∧
      C30RTod5OriginalPhysicalMaxwellGraphPoint h Λ W Er Φ En Zn x:=by
    let OQ:SpinRealMatrix:=(originalSelectedHarmonicTriad C k x).transpose
    have xt:=inK x hx
    have pt:=(C.chart (q x)).map_source (C.memSource (q x))
    have lp:0<Λ x:=(pot x (rP.trans_lt hx)).2.1
    have gj:ActualGraphOnMeasuredOpticalMetric (Γ x) (h x) (Λ x) (G.S (q x)).n
        (OQ *ᵥ G.X (q x)) Ajet ‖D.sameADMMass⁻¹ • x‖:=
      (the_original_ADM_mark_and_same_final_section_give_the_exact_optical_rank_one_identity_before_any_slope_bound
        H D σ sec C θ mark cut Rold (le_max_left _ _) (le_max_right _ _) x xt ((Rpot0.trans rP).trans_lt hx)
        (G.S (q x)) (K (q x)) (G.fE (q x)) (G.X (q x)) (G.db (q x)) (G.b (q x)) Ajet η (book (q x))
        ss (ce (q x)) (ci (q x)) unit orth np (nslot (q x)) (hs _ _ pt) (hp _ _ pt) lp).2
          (vjet x (rj.trans_lt hx)).2.2.2
    obtain ⟨sym,pos,data,bread,ort,_⟩:=
      the_true_optical_graph_gives_all_ADM_scalar_flux_inputs_in_either_orientation_of_the_measured_frame
        H D mark σ sec C θ x xt (G.S (q x)) (K (q x)) (G.fE (q x)) (G.X (q x)) (G.db (q x)) (G.b (q x)) Ajet
        (book _) (ce _) (ci _) (hs _ _ pt) (hp _ _ pt) gj
    have t1:t (q x)<1:=by
      rw [G.threshold (q x)]
      exact (actual_physical_slot_threshold_below_one (G.S (q x))).2.trans_lt (by norm_num)
    obtain ⟨Eread,Zread⟩:=actual_the_individual_same_EStar_and_Z_are_their_literal_original_ADM_vectors_in_either_Hodge_hand
      G k a U sub read x xt t1 hs hp
    let P:=changePairedFrame OQ (G.S (q x))
    let e:=OQ *ᵥ G.fE (q x)
    let XX:=signedComparisonShift OQ (G.X (q x))
    refine ⟨⟨sym,pos⟩,⟨Γ x,Ajet,‖D.sameADMMass⁻¹ • x‖,P,e,XX,data.graph,rank x (rr.trans_lt hx),
      data.rows,data.re,data.first,data.second,?_,?_⟩⟩
    · change En x=EStar P e (-(actualWeakErnstP Er x).im)
      rw [←bread]
      have e0:OQ *ᵥ EStar (G.S (q x)) (G.fE (q x)) (G.b (q x))=En x:=Eread
      calc
        _=OQ *ᵥ EStar (G.S (q x)) (G.fE (q x)) (G.b (q x)):=e0.symm
        _=_:=by unfold EStar;rw [Matrix.mulVec_sub,Matrix.mulVec_smul] <;> rfl
    · change Zn x=cross3 XX (OQ *ᵥ (G.S (q x)).c)
      rw [←every_true_orthogonal_triad_transports_the_same_physical_cross_through_its_signed_comparison_shift _ ort,Zread]
  have legal(x:E)(hx:R<‖x‖):0<Λ x ∧ (∀i j,h x i j=h x j i) ∧
      ∀v:V3,v≠0→0<spinPhysicalQuadratic (h x) v:=⟨(pot x (rP.trans_lt hx)).2.1,(receive x hx).1⟩
  have cs:= (actual_native_spin_frames_smooth O h hc (fun x hx=>(legal x hx).2.1)
    (fun x hx=>(legal x hx).2.2)).1
  have fields (V:RestActualSpatialDivergenceField C)(i:Ix3):
      ContDiffOn ℝ ∞ (fun y=>(U.symm (V.vector a (U y))) i) O:=by
    let Pr:E→L[ℝ]ℝ:=EuclideanSpace.proj i
    exact Pr.contDiff.comp_contDiffOn (U.symm.contDiff.comp_contDiffOn
      ((V.smooth a).comp U.contDiff.contDiffOn inA))
  have whole (V:RestActualSpatialDivergenceField C)(i:Ix3):
      ContDiffOn ℝ ∞ (fun y=>(actualSpinCoframe (h y) *ᵥ (U.symm (V.vector a (U y))).ofLp) i) O:=by
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    exact (((cs i 0).mul (fields V 0)).add ((cs i 1).mul (fields V 1))).add ((cs i 2).mul (fields V 2))
  have ws(i:Ix3):ContDiffOn ℝ ∞ (fun x=>W x i) O:=by
    have d:ContDiffOn ℝ ∞ (fun x=>normCutSpatialPartial u x i) O:=
      (show ContDiffOn ℝ ∞ (actualGraphIteratedAxisDerivative [i] u) (restActualExteriorOpen SPre)
        from actualGraph_same_smooth_height_words_regular _ (rest_actual_exterior_isOpen SPre) u us [i]).mono
          (fun _ hx=>rs.trans_lt hx)
    exact (sc.1.mono (fun _ hx=>rc.trans_lt hx)).mul (d.add ((tc i).1.mono (fun _ hx=>rc.trans_lt hx)))
  have ww:SV R 2 1 W:=fun i=>⟨ws i,by
    rw [show c30rTod5OriginalPowerLogWeight 1=actualOuterLogWeight from funext (fun _=>pow_one _)]
    exact W2 i⟩
  have cf(i j:Ix3):SS R 1 1 (fun x=>nativeSpinConformalMetric h Λ x i j-(1:SpinRealMatrix) i j):=by
    have h₂:SS R 2 2 (fun x=>nativeSpinConformalMetric h Λ x i j-(1:SpinRealMatrix) i j):=
      ⟨((metric i j).1.mono (fun _ hx=>rg.trans_lt hx)).sub contDiffOn_const,(metric i j).2⟩
    exact h₂.trade
  obtain ⟨T,TR,T1,final⟩:=
    c30rTod5_the_same_registered_physical_optical_graph_and_Maxwell_fields_pay_both_signed_original_infinity_errors_to_all_orders
      h Λ W Er Φ En Zn R D.sameADMMass ac jc r1 mp legal (fun x hx=>(receive x hx).2)
      (whole Ef) (whole Zf) (Ls.mono (fun _ hx=>rP.trans_lt hx)) ww cf
      (L0.restrict rP) (P1.restrict rP) (B0.restrict rP) (A1.restrict rP) (J1.restrict rP)
      (fun x hx=>(pot x (rP.trans_lt hx)).2.2)
  exact ⟨U,iso,read,T,r0.trans TR,T1,fun i j=>(cyl i j).2,
    fun i j=>(metric i j).2,clock,final⟩

#print axioms c30rTod5_the_same_original_uncut_horizontal_section_and_its_actual_Gauss_book_pay_both_signed_Maxwell_outerdata_rows_in_the_literal_harmonic_chart
end
end EMClassification.Tod4
