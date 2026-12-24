import C30RSeatEndsTheTruePhysicalWordsAndTheirLinearScaledErrorsStayUniformWhenTheFourDimensionalFieldsAreAugmentedByOneMoreOfTheirOriginalSpatialOrTimeDerivativesR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.Recovery Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators Matrix Manifold
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "RC" => (ModelWithCorners.prod RModel PC)
local notation "RRC" => (ModelWithCorners.prod RModel RC)
local notation "V₃" => (ℝ×(ℝ×ℝ))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]


universe v
local notation "W" => originalSharpAnnularVectorJet

/-- The same compact set contains the two *actual* field-value vectors,
including the original parameter. Smooth functions need only be defined on
an open neighbourhood of that compact value body. -/
theorem all_actual_four_dimensional_words_of_a_smooth_nonlinear_parameterized_end_deformation_preserve_the_linear_physical_annulus_error
 {P:Type*}(S:Set E)(step:P→ℝ)(en:∀p,0≤step p)(O:P→Set E)(oo:∀p,IsOpen (O p))(live:∀p,S⊆O p)
 (I:List Ix4):
 ∀{X:Type v}[NormedAddCommGroup X][NormedSpace ℝ X][FiniteDimensional ℝ X](U K:Set X),
 IsOpen U→IsCompact K→Convex ℝ K→K⊆U→
 ∀(F:X→ℝ),ContDiffOn ℝ ∞ F U→∀(f h:P→E→X),
 (∀p,ContDiffOn ℝ ∞ (f p) (O p))→(∀p,ContDiffOn ℝ ∞ (h p) (O p))→
 (∀p,MapsTo (f p) (O p) U)→(∀p,MapsTo (h p) (O p) U)→
 (∀p,MapsTo (f p) S K)→(∀p,MapsTo (h p) S K)→OriginalSharpAnnularJetControl S step f h→
 ∃C≥0,∀p,∀z∈S,|gncActualOrdinaryWord I (F ∘ f p) z-gncActualOrdinaryWord I (F ∘ h p) z|≤C*step p:=by
 induction I using List.reverseRecOn with
 | nil=>
   intro X _ _ _ U K uo kc cv ku F Fs f h fs hs fu hu fk hk ctrl
   obtain ⟨_,_,b,bp,data⟩:=ctrl []
   have dc:ContinuousOn (fun q:X=>‖fderiv ℝ F q‖) K:=by
     intro q hq
     exact (((Fs.contDiffAt (uo.mem_nhds (ku hq))).fderiv_right (m:=∞) (by simp)).continuousAt.norm).continuousWithinAt
   obtain ⟨M,lim⟩:=(kc.image_of_continuousOn dc).bddAbove
   let L:=max 0 M
   have Lp:0≤L:=le_max_left _ _
   refine ⟨L*b,mul_nonneg Lp bp,?_⟩
   intro p z hz
   change |F (f p z)-F (h p z)|≤_
   rw [←Real.norm_eq_abs]
   have D:∀x∈K,DifferentiableAt ℝ F x:=fun x hx=>(Fs.contDiffAt (uo.mem_nhds (ku hx))).differentiableAt (by simp)
   have B:∀x∈K,‖fderiv ℝ F x‖≤L:=fun x hx=>(lim (mem_image_of_mem _ hx)).trans (le_max_right _ _)
   have m:=cv.norm_image_sub_le_of_norm_fderiv_le D B (hk p hz) (fk p hz)
   calc _≤L*‖f p z-h p z‖:=m
        _≤L*(b*step p):=mul_le_mul_of_nonneg_left (data p z hz).2.2 Lp
        _=_:=by ring
 | append_singleton I i ih=>
   intro X _ _ _ U K uo kc cv ku F Fs f h fs hs fu hu fk hk ctrl
   let lift:=fun (a:E→X)(z:E)=>(a z,W [i] a z)
   let U':=U×ˢ(univ:Set X)
   obtain ⟨b,bp,_,_,db⟩:=ctrl [i]
   let K':=K×ˢMetric.closedBall (0:X) b
   have own:K'⊆U':=fun _ hz=>⟨ku hz.1,mem_univ _⟩
   let Φ:=fun q:X×X=>fderiv ℝ F q.1 q.2
   have ps:ContDiffOn ℝ ∞ Φ U':=by
     intro q hq
     have a:ContDiffAt ℝ ∞ (fun w:X×X=>fderiv ℝ F w.1) q:=
        ((Fs.contDiffAt (uo.mem_nhds hq.1)).fderiv_right (m:=∞) (by simp)).comp q contDiffAt_fst
     exact (a.clm_apply contDiffAt_snd).contDiffWithinAt
   have cs(a:E→X)(p:P)(ac:ContDiffOn ℝ ∞ a (O p)):ContDiffOn ℝ ∞ (lift a) (O p):=
       ac.prodMk (original_sharp_annular_vector_words_keep_true_smoothness _ (oo p) a ac [i])
   have within(a:E→X)(p:P)(ac:ContDiffOn ℝ ∞ a (O p))(au:MapsTo a (O p) U):
       EqOn (gncActualOrdinaryWord [i] (F ∘ a)) (Φ ∘ lift a) (O p):=by
     intro z hz
     have da:=(ac.contDiffAt ((oo p).mem_nhds hz)).differentiableAt (by simp)
     have dF:=(Fs.contDiffAt (uo.mem_nhds (au hz))).differentiableAt (by simp)
     change fderiv ℝ (F ∘ a) z (eAxis i)=fderiv ℝ F (a z) (fderiv ℝ a z (eAxis i))
     rw [(dF.hasFDerivAt.comp z da.hasFDerivAt).fderiv];rfl
   have inside_f:∀p,MapsTo (lift (f p)) S K':=by
     intro p z hz
     exact ⟨fk p hz,by simpa only [Metric.mem_closedBall,dist_zero_right] using (db p z hz).1⟩
   have inside_h:∀p,MapsTo (lift (h p)) S K':=by
     intro p z hz
     exact ⟨hk p hz,by simpa only [Metric.mem_closedBall,dist_zero_right] using (db p z hz).2.1⟩
   have next:=the_original_compact_deformation_jet_prices_are_preserved_when_the_actual_family_and_all_its_limiting_values_are_lifted_with_the_same_directional_derivative S step en O oo live f h fs hs ctrl i
   obtain ⟨C,cp,go⟩:=ih U' K' (uo.prod isOpen_univ) (kc.prod (isCompact_closedBall 0 b)) (cv.prod (convex_closedBall (0:X) b)) own Φ ps (fun p=>lift (f p)) (fun p=>lift (h p))
     (fun p=>cs _ p (fs p)) (fun p=>cs _ p (hs p)) (fun p z hz=>⟨fu p hz,mem_univ _⟩) (fun p z hz=>⟨hu p hz,mem_univ _⟩)
     inside_f inside_h next
   refine ⟨C,cp,?_⟩
   intro p z hz
   rw [actualNH_native_word_compose_append I [i],actualNH_native_word_compose_append I [i]]
   have w(a:E→X)(as:ContDiffOn ℝ ∞ a (O p))(au:MapsTo a (O p) U):gncActualOrdinaryWord I (gncActualOrdinaryWord [i] (F ∘ a)) z=gncActualOrdinaryWord I (Φ ∘ lift a) z:=
      actualNH_native_word_agrees_on_the_same_open_room _ (oo p) I _ _ (within a p as au) (live p hz)
   rw [w _ (fs p) (fu p),w _ (hs p) (hu p)]
   exact go p z hz
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.all_actual_four_dimensional_words_of_a_smooth_nonlinear_parameterized_end_deformation_preserve_the_linear_physical_annulus_error
