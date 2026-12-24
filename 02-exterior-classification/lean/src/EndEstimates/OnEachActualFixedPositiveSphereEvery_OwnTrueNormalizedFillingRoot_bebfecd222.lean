import C30RTod6TheTrueFiniteAngularCoverOfEveryOrdinaryAndMixedEndRetainsItsSameOpenPhysicalFlightTwoSpacetimeTimeSignsAndOriginalGraphForEachLateRoot
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric ContinuousLinearMap Matrix ClassificationInput WedgeEdge TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
local notation "I₂"=>𝓘(ℝ,Ω)
local notation "PC"=>(RModel.prod I₂)
variable {M S I J:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 [ChartedSpace E M][IsManifold STModel ∞ M][TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}[Fintype I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Q"=>C30RBase H

variable {T:Type*}[TopologicalSpace T][CompactSpace T]
/-- On the sphere originally labelled at time zero the measured material angle is evaluated at the transported mark at the *actual* height. The finite receiving atlas, its observer price and the range of radii are fixed before the filling or its root. Every output is on that one original marked point. -/
theorem c30rTod6_every_original_zero_time_mark_of_the_actual_positive_sphere_receives_its_own_co_rotating_material_clock_and_its_whole_native_filling_flight
 (J:Type*)(N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(i:I)(mark:Y i≃ₜT)(θ:T→OpenPartialHomeomorph T Ω)
 (Xw:T→E→M)(near:T→Set T)(eligible:∀a,near a⊆(θ a).source)(act:StationaryFlow (Y i))
 (κ μ η B b₀ σ:ℝ)(sig:σ^2=1)(cuts:ℕ→ℝ)
 (receipt:C30RTod6TheTrueWholePositiveRimMeasuresItsOwnActualRegisteredNativeRootAndMaterialClockOnACommonFiniteCover J N Qe e i mark θ Xw near act κ μ η B b₀ σ cuts):
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 ∃m≥1,∃page:Finset T,∃δ>0,∀ε∈Ioc (0:ℝ) δ,∃N₀:ℕ,∀n≥N₀,
 ∀(b c:I→ℝ)(outer:I→Bool)(φ:I→ℝ→ℝ),
 b i=cuts n → (∀k,b k+1+Real.log 8<c k)→(∀k,StrictAnti (φ k))→(∀k,φ k (b k)=1)→
 ∀(X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]V)
   (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q J Ω)
   (R:C30RTod5ActualSameTruncationShellRoster A L I)(band:Set ℝ)
   (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
   (old:Bool×Q)(terminal:J)(base:c30rTod5SameOriginalCut e c),
   (∀k,R.side k=Subtype.val ⁻¹' (e k).source)→
   (∀k,let g:=(c30rTod5PhysicalDepthGap (outer k) (c k) (b k))⁻¹
       let eps:=c30rTod5OriginalRatioScale (outer k) (c k)
       R.hi k=g*(if outer k then 2*eps else 3*eps/4))→
   let K:=c30rTod5SameOriginalCut e c
   let d:=X.radius∘(Subtype.val:K→Q)
   let D:=ActualFillingDouble d
   let C:=A.closedWrittenDoubleCover.repackNative L
   letI:=C.sameChartedSpace d
   letI:=C.sameDoubleIsManifold d
   let Z:=W.actualWholePhysicalFill old terminal
   ∀[T2Space D][PreconnectedSpace D]
     (A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')
     (j:D→C30RTod5SignedFillIndex H J),
     (∀x,A'.chart x=C.chart (j x))→(∀p:K,0<d p→j (actualFillingDoubleIncl d true p)=.inl (true,p.val))→
     (∀s∈band,∀x y,F.G s x y=Z.actualTensor s (j x) y)→
     ∀(s:ℝ),s∈band→s∈Icc (0:ℝ) 1→∀(ref:D)(u:D→ᵇℝ),
     C30RTod5ActualNormalizedSharpZero F ref s u→
     (∀p y,y∈(A'.chart p).target→∃L':E≃L[ℝ]E,∀v w,actualFillingPair4 (F.G s p y) v w=graphMinkowskiPair (L' v) (L' w))→
     (∀v:D,v.val.2.val∈(e i).source ∧ b₀≤(e i v.val.2.val).1→|u v|≤B)→
     ∀w:Y i,let q₀:Q:=(e i).symm (-Real.log ε,w)
     ∃hit:q₀∈K,let node:=actualFillingDoubleIncl d true ⟨q₀,hit⟩
     let atTime:=u node/σ
     let turned:=act.eval atTime w
     ∃a∈page,let k:=mark.toOpenPartialHomeomorph.trans (θ a)
     let y:=k turned
     let q:=fun (v:V×ℝ)=>(e i).symm (-Real.log (ε*v.1 0),act.eval (-v.2) (k.symm (y+ε • (v.1 1,v.1 2))))
     let h:V→ℝ:=c30rTod6LiteralCorotatingRoofOfAnActualUnchangedPositivePage K (actualFillingDoubleIncl d true) (fun v=>u v) σ q
     let jh:=actualGraphTiltedRepackImmersion h
     let ph:=actualGraphVerticalPhysicalSlope h
     let xc:V:=WithLp.toLp 2 (fun v:Ix3=>if v=0 then 1 else 0)
     let z:=jh xc
     let g:=c30rTod6OriginalPhysicalPositiveZoom (Xw a) (c30rGlobalSharpTensor Qe s) μ η κ ε y
     let normal:=stationaryGraphNormalCoord g ph z
     ∃P:OpenPartialHomeomorph Q D,∃U:Opens V,∃O:Opens E,
      xc∈U ∧ z∈O ∧ turned∈k.source ∧ q₀∈P.source ∧ P q₀=node ∧
      h xc=atTime ∧ q (xc,h xc)=q₀ ∧
      (∀v∈U,∀t:ℝ,q (v,t)∈P.source ∧ ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel ∞ q (v,t)) ∧
      ContDiffOn ℝ ∞ h U ∧ (∀v∈U,σ*h v=u (P (q (v,h v)))) ∧
      (∀v∈P.source,v∈(extChartAt CutModel q₀).source→let ek:=extChartAt CutModel q₀
          P v∈(A'.chart (P q₀)).source ∧ A'.chart (P q₀) (P v)=ek v ∧ ∀t:ℝ,
          (F.nativeSharp s).metricAt 0 (P q₀) (actualAxisRepack.symm (t,ek v))=
            c30rGSharpFromOriginal N Qe q₀ s (actualAxisRepack.symm (t,ek v))) ∧
      (∀v∈O,let u₀:=actualAxisRepack v
        (N.product (σ*u₀.1,q (u₀.2,u₀.1))).val=Xw a (c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ η κ v)) ∧
      IsUnit (g z).det ∧ (g z).transpose=g z ∧ (∃L₀:E≃L[ℝ]E,∀v w,chartB g z v w=graphMinkowskiPair (L₀ v) (L₀ w)) ∧
      g z 0 0<0 ∧ (g z)⁻¹ 0 0<0 ∧
      0<stationaryGraphPressure g ph z ∧ chartB g z normal normal= -1 ∧ actualGraphImmersionMaximalGauge g jh (stationaryGraphNormalCoord g ph∘jh) xc=0 ∧
      -chartB g z normal (graphActualTemporalObserver g (axisRead 0) z)≤m:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 obtain ⟨rad,rp,m,mp,tabs,pick,foot,centreSets,angular,patches,cover,δ,δp,finish⟩:=receipt
 refine ⟨m,mp,tabs.image pick,δ,δp,?_⟩
 intro ε he
 obtain ⟨n₀,beyond⟩:=finish ε he
 refine ⟨n₀,?_⟩
 intro n hn b c outer φ eq late anti one X L A roster band W old terminal base side scale K d D C Z
 letI:ChartedSpace V D:=C.sameChartedSpace d
 letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
 intro t2 conn A' F idx charts tags fields s sb sf ref u sol lor bounded w q₀
 let ext:Q→ℝ:=fun v=>if h:v∈K then u (actualFillingDoubleIncl d true ⟨v,h⟩) else 0
 let t:=ext q₀/σ
 let wy:=act.eval t w
 obtain ⟨j,jl,atFoot⟩:=cover (mark wy)
 have good:mark wy∈near (pick j) ∧ θ (pick j) (mark wy)∈centreSets j:=(patches j).2.2.2 (mark wy) atFoot
 let k:=mark.toOpenPartialHomeomorph.trans (θ (pick j))
 have valid:wy∈k.source:=⟨Set.mem_univ _,eligible _ good.1⟩
 let y:=k wy
 have hy:y∈centreSets j:=good.2
 let box:={v:V| |c30rTod5FiniteComparisonLog rad v|≤rad ∧ |v 1|≤angular j ∧ |v 2|≤angular j}
 let xc:V:=WithLp.toLp 2 (fun v:Ix3=>if v=0 then 1 else 0)
 have c₀:xc 0=1:=rfl
 have c₁:xc 1=0:=rfl
 have c₂:xc 2=0:=rfl
 obtain ⟨_,_,_,_,_,_,coords,_,_⟩:=c30rTod5_the_same_smooth_local_maximal_graph_needs_no_height_and_angle_extension_inside_its_actual_positive_ray_box rad (angular j) rp (patches j).2.2.1
 have rlo:Real.exp (-rad)≤1:=by simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr (neg_nonpos.mpr rp.le))
 have rhi:1≤Real.exp rad:=by simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr rp.le)
 have θp:0≤angular j:=(patches j).2.2.1.le
 have xcBox:xc∈box:=(coords xc).mpr (by rw [c₀,c₁,c₂];exact ⟨⟨rlo,rhi⟩,⟨neg_nonpos.mpr θp,θp⟩,neg_nonpos.mpr θp,θp⟩)
 obtain ⟨U,boxU,choosePage⟩:=beyond n hn j jl
 obtain ⟨P,ps,pi,root⟩:=choosePage b c outer φ eq late anti one X L A roster band W old terminal base side scale
 let q:=fun (v:V×ℝ)=>(e i).symm (-Real.log (ε*v.1 0),act.eval (-v.2) (k.symm (y+ε • (v.1 1,v.1 2))))
 let h:V→ℝ:=c30rTod6LiteralCorotatingRoofOfAnActualUnchangedPositivePage K (actualFillingDoubleIncl d true) (fun v=>u v) σ q
 let jh:=actualGraphTiltedRepackImmersion h
 let g:=c30rTod6OriginalPhysicalPositiveZoom (Xw (pick j)) (c30rGlobalSharpTensor Qe s) μ η κ ε y
 obtain ⟨reg,room,⟨O,boxO,openData⟩,opp,hs,values,penalty,angle⟩:=root A' F idx charts tags fields s sb sf ref u sol lor bounded y hy
 have xu:xc∈U:=boxU xcBox
 have eqxy:y+ε • (xc 1,xc 2)=k wy:=by rw [c₁,c₂];change y+ε • (0:Ω)=_;simp [y]
 have ret:q (xc,t)=q₀:=by
   change (e i).symm (-Real.log (ε*xc 0),act.eval (-t) (k.symm (y+ε • (xc 1,xc 2))))=(e i).symm (-Real.log ε,w)
   rw [c₀,mul_one,eqxy,k.left_inv valid]
   change (e i).symm (-Real.log ε,act.eval (-t) (act.eval t w))=_
   rw [←act.add,neg_add_cancel,act.zero]
 have psrc:q₀∈P.source:=ret ▸ (room xc xu t).1
 obtain ⟨hit,pread⟩:=pi q₀ psrc
 let node:=actualFillingDoubleIncl d true ⟨q₀,hit⟩
 have htim:t=u node/σ:=by
   change (if v:q₀∈K then u (actualFillingDoubleIncl d true ⟨q₀,v⟩) else 0)/σ=u (actualFillingDoubleIncl d true ⟨q₀,hit⟩)/σ
   split
   · rfl
   · rename_i no; exact (no hit).elim
 have tAt:t=h xc:=( (values xc xu).2.1 t).mp (by
    change σ*t=u (P (q (xc,t)))
    rw [ret,pread,htim]
    change σ*(u node/σ)=u node
    have nz:σ≠0:=by intro z;rw [z,zero_pow (by decide : 2≠0)] at sig;norm_num at sig
    field_simp)
 have hmark:q (xc,h xc)=q₀:=tAt ▸ ret
 let z:=jh xc
 have ts:z 0=h xc:=(c30rLead14_actualAxisRepack_symm_reads_all_slots (h xc,xc)).1
 have ss(a:Ix3):z a.succ=xc a:=(c30rLead14_actualAxisRepack_symm_reads_all_slots (h xc,xc)).2 a
 have zbox:z∈c30rTod5ClosedRectangularPhysicalComparisonBox B rad (angular j):=by
   have ht:|h xc|≤B:=(values xc xu).1
   change z 0∈Icc (-B) B ∧ z 1∈Icc (Real.exp (-rad)) (Real.exp rad) ∧ z 2∈Icc (-(angular j)) (angular j) ∧ z 3∈Icc (-(angular j)) (angular j)
   have z1:z 1=1:=(ss 0).trans c₀
   have z2:z 2=0:=(ss 1).trans c₁
   have z3:z 3=0:=(ss 2).trans c₂
   rw [ts,z1,z2,z3]
   exact ⟨abs_le.mp ht,⟨rlo,rhi⟩,⟨neg_nonpos.mpr θp,θp⟩,neg_nonpos.mpr θp,θp⟩
 have zo:z∈O:=boxO zbox
 have zn:=openData z zo
 have cen:=penalty xc xcBox
 use hit
 change ∃a∈tabs.image pick,_
 refine ⟨pick j,Finset.mem_image.mpr ⟨j,jl,rfl⟩,?_⟩
 change (∃(P':OpenPartialHomeomorph Q D)(U':Opens V)(O':Opens E),_)
 rw [←htim]
 refine ⟨P,U,O,xu,zo,valid,psrc,pread,tAt.symm,hmark,?_,hs,?_,?_,?_,zn.1,zn.2.1,zn.2.2.1,(opp z zbox).1,(opp z zbox).2,cen.1,cen.2.1,cen.2.2,angle xc c₀ c₁ c₂⟩
 · exact room
 · intro v hv;exact ((values v hv).2.1 (h v)).mpr rfl
 · intro v pv pin;exact reg q₀ v psrc pv pin
 · intro v vv;exact (openData v vv).2.2.2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_original_zero_time_mark_of_the_actual_positive_sphere_receives_its_own_co_rotating_material_clock_and_its_whole_native_filling_flight
