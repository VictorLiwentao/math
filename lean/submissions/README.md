# Independent proof checks

Each per-draft configuration names a standalone Challenge and a Solution. In the local protected replay, Palomar’s verifier tools checked the Challenge imports and compiled the statements under a fresh module name. The comparator checked the separately built Solution against those statements. Lean, NanoDa and con-ron accepted each Solution export. Each hash identifies the exact Solution export that passed the three kernels.

## First five individual projects

| Draft and configuration | Compared targets | Declarations replayed by con-ron | Solution export SHA-256 |
| --- | ---: | ---: | --- |
| [bounded-displacement-set-density](bounded-displacement-set-density/comparator.json) | 1 | 2,181 | `5a7dd606c84978688846c80db0574d62017a32bd698f672489599fb5f9610fb8` |
| [computable-online-learning-certificates](computable-online-learning-certificates/comparator.json) | 2 | 5,042 | `39b1d64db0fe7f821f532a4e14dabe51887bdbd208d1672a594d3eeeb3e7939e` |
| [packing-cutoff](packing-cutoff/comparator.json) | 1 | 1,583 | `be6edeac3556f3054025f20e2dda1b50fe16f06004dd1d2059f5ebf619d0b5fe` |
| [packing-powers](packing-powers/comparator.json) | 1 | 1,905 | `6ccdc4c68b05edd3d7e54347905eadc1602d994bda314c0b046cfd0d85c514e8` |
| [selected-disagreement-dimension](selected-disagreement-dimension/comparator.json) | 2 | 7,533 | `70bd56cc7c3ab14abd4adcf6047339a1886fae41ac258751ca51d4dfa8993c2b` |

All seven targets in the first table use `propext`, `Classical.choice`, and `Quot.sound`. The Solution library contains the complete proofs. Each paper directory includes the scope, source revisions and alignment with the mathematical text in `formalization.yaml`.

## Five more proofs from the original catalogue

The verifier built each standalone Challenge under a fresh module name. Lake Comparator compared it with the exported Solution, and all three kernels accepted the proof. The Challenge, Solution and their imported project modules matched the corresponding repository files byte for byte.

| Draft and configuration | Compared targets | Declarations replayed by con-ron | Solution export SHA-256 |
| --- | ---: | ---: | --- |
| [ramsey-finite-partition-model](ramsey-finite-partition-model/comparator.json) | 1 | 5,807 | `a1c4878e6a971ba57ea687198eed1f72571b399faaa25c6f94d07c38802c4dda` |
| [singleton-core-density](singleton-core-density/comparator.json) | 1 | 8,690 | `304544b874478debd46743f9d66801029ec03c1fd0363a5972eb6293c13b4e2e` |
| [packing-separators](packing-separators/comparator.json) | 6 | 2,079 | `ec9bb27a08fbee9cd8e5484123f7ba630a34a259c6e30a289baa818eb3bdaf35` |
| [bounded-jump-automaton](bounded-jump-automaton/comparator.json) | 1 | 11,789 | `a71ed6c84f419828db4dff013c371c08ce1f5a32486a6bbb8391954fa761153a` |
| [private-language-identification](private-language-identification/comparator.json) | 2 | 18,749 | `c9992a9addb65b001b2fa62cb48984f1665d8aecad67498353078835469def23` |

Of these 11 targets, 10 use all three standard axioms. `PackingSeparator.physical_iff` uses `propext` and `Quot.sound`.

## Packing, lattice paths, private generation and algebraic closures

The five protected comparisons cover 13 targets. Every target depends on `propext`, `Classical.choice`, and `Quot.sound`. The Challenge, Solution and their imported project sources matched the repository files byte for byte.

| Draft and configuration | Compared targets | Declarations replayed by con-ron | Solution export SHA-256 |
| --- | ---: | ---: | --- |
| [fuss-dyck-peaks](fuss-dyck-peaks/comparator.json) | 1 | 47,854 | `445c5eb71d3006e1e46d9c1717cbcbf78dfda74d7423e70ced6dc89cd10dfc00` |
| [packing-factorization](packing-factorization/comparator.json) | 3 | 5,126 | `707ce269d1a0774558620121cf03065a549a37b638b1d4fa83d3e9c6c8df3b11` |
| [private-generation-without-witness-bound](private-generation-without-witness-bound/comparator.json) | 1 | 14,740 | `bd3f422f9c23fb651e22d4f955f533bf8b3a55c793b5878caab9e3f99d6c42dd` |
| [private-generation-uncountable](private-generation-uncountable/comparator.json) | 7 | 29,171 | `bb4e5b2d83a3ce1e801ecd325748d2a3fd23f0931b09b8656d0bd7737429b133` |
| [algebraic-closures-partition-model](algebraic-closures-partition-model/comparator.json) | 1 | 22,170 | `eda717c65d7270e229f28f4e8fa56ca0e39661167d06e8c9a43ad0dc69121c25` |

## Rational Dyck paths, partition models and learning

The five protected comparisons cover 8 targets. Every target depends on `propext`, `Classical.choice`, and `Quot.sound`. The Challenge, Solution and their imported project sources matched the repository files byte for byte.

| Draft and configuration | Compared targets | Declarations replayed by con-ron | Solution export SHA-256 |
| --- | ---: | ---: | --- |
| [rational-dyck-run-return](rational-dyck-run-return/comparator.json) | 2 | 9,820 | `7fa6b9e522b6c92634e9e554396496e6f94e3292b1acd17d014cb4031406032f` |
| [amorphous-sets-finite-partition-model](amorphous-sets-finite-partition-model/comparator.json) | 1 | 5,842 | `a9b640f57064f19e09cd289a6dca71b681e64e20e527064cc3b807455bcfab02` |
| [well-orderable-unions-partition-model](well-orderable-unions-partition-model/comparator.json) | 1 | 7,808 | `91b133710ed767a7cfbd150dfae420a03f1087d65476a1b6af35c304a381637b` |
| [universal-multiclass-processes](universal-multiclass-processes/comparator.json) | 2 | 17,179 | `2d827a706e96ef4fa98a7639d58ca0fd554a46aaaf51bb6ee46d0f0f379ce7ed` |
| [prompted-generation-oracle](prompted-generation-oracle/comparator.json) | 2 | 28,758 | `4db9b723ccb8c9ead42fc85e9219e60d34857c20ca7f8f42a7179124a5a765db` |

## Formalizations from the expanded catalogue

Each reference in this group compiles independently with a checked proof body. The exported solution was replayed in Lean, NanoDa and con-ron. The metadata records the manuscript statement and its scope.

| Draft and configuration | Compared targets | Declarations replayed by con-ron | Solution export SHA-256 |
| --- | ---: | ---: | --- |
| [projective-amorphous-powers](projective-amorphous-powers/comparator.json) | 4 | 8,343 | `f00c2acc707dd3eb3d51414232e51bea1c1530ed609a7c1200a9057abdc73b1e` |
| [rigidity-ordinal-cubes](rigidity-ordinal-cubes/comparator.json) | 3 | 1,749 | `1d445819f58a6c0881ae6ed4dffbdc64d9ed5137430941db05a5029f398606bb` |
| [symmetric-erm](symmetric-erm/comparator.json) | 1 | 10,390 | `a5deec008cce24912324dcfb7fe75c42025f9c6e0af8b8ed64e9206a596b8cf0` |
| [binary-bandit-independence](binary-bandit-independence/comparator.json) | 10 | 32,841 | `ba0da73e0ce6c04714304859e475127428ea23ae62a408cbf53e2b39861a1a1c` |
| [resistance-blind-lifts](resistance-blind-lifts/comparator.json) | 1 | 34,387 | `4c7e9e1e1b91818be199d93da90168655ed69e5c8c263d2459ae910349ba444e` |
| [joint-distance-forest-counts](joint-distance-forest-counts/comparator.json) | 3 | 11,253 | `f41cf446b25ffb06e1199fbee538c9e03b99c8fce8af25f2c8e539bfc2e2af8c` |
| [rado-prime-ideal](rado-prime-ideal/comparator.json) | 2 | 4,873 | `5c226573564d97ec88e644026dd6b9e77fa21d218219b557b9a4c88a5529b0f7` |
| [finite-choice-frucht](finite-choice-frucht/comparator.json) | 3 | 2,110 | `911eacd4f020c55ac513856f19837fecf5dbf8262f5e4b975d574165a4de812a` |
| [domination-cobipartite-obstructions](domination-cobipartite-obstructions/comparator.json) | 4 | 5,744 | `2d8e11e18cede27449caeb53c82a4eb29a977de63e6548c7c901126c5b2109c4` |
| [emx-without-monotone-compression](emx-without-monotone-compression/comparator.json) | 2 | 35,007 | `fe3f27d070110f687db91839a654a533e0b3aa2062e6e1a844e185ea9748d500` |
| [projective-amorphous-powers-pregeometry](projective-amorphous-powers-pregeometry/comparator.json) | 2 | 7,118 | `a06f77369b1151d2493c1a12a2b4182cc38fa047a2c5a70340d98728f9dc3d20` |
| [finite-choice-frucht-principles](finite-choice-frucht-principles/comparator.json) | 2 | 2,389 | `6ecfd1b4c90eb9f3bbe127f61053b84bd7eb6972a9cdf05aba7db6849c79c91d` |
| [rado-prime-ideal-atoms](rado-prime-ideal-atoms/comparator.json) | 1 | 2,025 | `3cbb687fff8678e24fbdb660e23c4af30882dee04c833817c8199e8596f02beb` |
| [high-confidence-mis-queries](high-confidence-mis-queries/comparator.json) | 2 | 16,968 | `37a6fdd125ad08e35a54b213f46591008025a4ac99aa56ce3a79cb8160d151e9` |
| [resistance-completion](resistance-completion/comparator.json) | 4 | 12,994 | `0534dd9d14188de6fc130d12f20ccf580636416ba060f2617b001ae101de6de1` |
| [joint-distance-forest-counts-classification](joint-distance-forest-counts-classification/comparator.json) | 6 | 17,891 | `dc10f49b32a657540b978ce8c245d6b36a183e6e7d19d8510dac8347d943c397` |
| [projective-amorphous-powers-indiscernibles](projective-amorphous-powers-indiscernibles/comparator.json) | 1 | 9,085 | `ba55da3f28b5b7c1f00a23905b589548d3603c0b89a48c4bf4ee6c2ac5f49e52` |
| [shortest-path-homomorphisms](shortest-path-homomorphisms/comparator.json) | 3 | 17,905 | `f5283ebd93fef2176d5d7aa697c15ec6af255136a8b839809095056d69310978` |
| [global-relu-moments](global-relu-moments/comparator.json) | 3 | 36,366 | `a501a01223489519f9adf53d4ee8852ff510ff9118af43398cd87331e7c4bbd6` |
| [frucht-and-weak-antifoundation](frucht-and-weak-antifoundation/comparator.json) | 2 | 689 | `b16fdb843f8e25523f5c872ef0bc8f190eda2ab62ea93e8c656f633b65413f2a` |
| [projective-amorphous-powers-extraction](projective-amorphous-powers-extraction/comparator.json) | 1 | 7,216 | `02ccf0c51e3082a677264a7cdaad89088674b71160ca584c52f6ddfc611e6123` |
| [resistance-completion-stability](resistance-completion-stability/comparator.json) | 7 | 37,990 | `8318464c447db103b0365f5fe8849d2a04da3789f80db898ed2d91664c196bfd` |
| [private-list-learning-on-products](private-list-learning-on-products/comparator.json) | 3 | 26,769 | `e3c400314663a0102e21b79c88ea23141c7f6f3f1a42f96074b2f0884bea43b7` |
| [chain-words-from-fundamental-support](chain-words-from-fundamental-support/comparator.json) | 5 | 7,770 | `aca0335ff5340d5545590253aa32a44743db20327e8b3f68ea56778c4c75329f` |
| [frucht-and-weak-antifoundation-implication](frucht-and-weak-antifoundation-implication/comparator.json) | 7 | 2,474 | `366a7b42273b619aabc4ba5aa09acc2250322dac0de7d7e7bf8cfa7dadef86c6` |
| [projective-amorphous-powers-support](projective-amorphous-powers-support/comparator.json) | 2 | 5,036 | `e8bc41a8e205c456118dda1484ed3e7729cc1378c5779d823e3e1f161cf40fa2` |
| [global-relu-moments-univariate](global-relu-moments-univariate/comparator.json) | 2 | 49,135 | `d8e8068c168c974f67723361d741ae103e249fc1f11197f31621460014c0aff8` |
| [strong-settling-orders](strong-settling-orders/comparator.json) | 3 | 4,551 | `066a319b7337d22b47f822df7bf3d66fed060d0072b43063a73d35160430685e` |
| [projective-amorphous-powers-sufficiency](projective-amorphous-powers-sufficiency/comparator.json) | 2 | 7,372 | `47baf671096f5dbe3206800a76b816c40b7fcad2ab748c357a25dc5b6d558734` |
| [projective-amorphous-powers-equivalence](projective-amorphous-powers-equivalence/comparator.json) | 1 | 11,581 | `48bf208a9d7663212f239e39344cd8136285da7b2a258fc6e0acd232b9501aed` |
| [relu-combinatorial-stability](relu-combinatorial-stability/comparator.json) | 1 | 33,344 | `6a5735cd90449da3468fc4c17733ca417648fdb356587c6e9e19ed2435c5c15f` |
| [strong-settling-orders-signals](strong-settling-orders-signals/comparator.json) | 6 | 5,416 | `bff27ad681c6d4b558de021e5f5110ee51ce3cc96f70b42c76fb287a66551676` |
| [choice-at-omega-one](choice-at-omega-one/comparator.json) | 6 | 13,571 | `66908e08acd894f2033ac93aeaf9282c97b2e77d163e80c0e3231aab9d0565e0` |
| [projective-amorphous-powers-zf-coordinate](projective-amorphous-powers-zf-coordinate/comparator.json) | 1 | 2,466 | `0b66fb7a3acd606d4d7b219c8719fe8e2b4a012b8f46dc666d2b98854c38ba08` |
| [choice-at-omega-one-edm](choice-at-omega-one-edm/comparator.json) | 3 | 13,028 | `dde3fa057d88299ace0326deac7ed54a241036875ffa9296295d122a2f66a406` |
| [edm-countable-unions-rows](edm-countable-unions-rows/comparator.json) | 3 | 5,367 | `6f6ef7bb72c0bf7a919304c8b07aa6a49b96b059452baa14682e9f0cfffccc2b` |
| [atomic-oscillating-growth](atomic-oscillating-growth/comparator.json) | 2 | 17,618 | `92b1667ca74b2dd83ae78e55aea4425548b8f16b9ee02f6e831b46e785d53778` |
| [one-colouring-probe](one-colouring-probe/comparator.json) | 3 | 10,497 | `f645e1b619f30b82f700a9f567ea3979ea6f7565d382f73e8df0ebe4f9fa9f20` |
| [projective-amorphous-powers-zf-ordered-images](projective-amorphous-powers-zf-ordered-images/comparator.json) | 2 | 7,610 | `a5b83724267f6a034573e1ec894573f3e5273ed29ce56e4b4f89d329556e705c` |
| [universal-wadge-rank](universal-wadge-rank/comparator.json) | 4 | 19,987 | `4fc7e8865fc63a7852489a1e93b375f1bb1f3c6adefd67fb6b4db0ac08fbdab7` |
| [spherical-cross-entropy-rate](spherical-cross-entropy-rate/comparator.json) | 2 | 43,693 | `4785cb1d18b3f91b345585a0bb0a68370700c479a5fb6b2a422060c06a13151a` |
| [rooted-tree-destruction](rooted-tree-destruction/comparator.json) | 1 | 6,723 | `8588d720ec07ef4b505d1d6acadafb2ad3a51adf9ff6ebe19b046781cb63ca4b` |
| [bouncer-tape-inclusion](bouncer-tape-inclusion/comparator.json) | 2 | 1,545 | `285db92dde4b155bf3c3adc728f8391970b354821ba9b2e983322c670b464458` |
| [egorov-finite-measure-spaces](egorov-finite-measure-spaces/comparator.json) | 3 | 16,341 | `63c42f431ef6a5c57a2bf18aeeac92b28e346dfd65530b7129ed685e20a1641a` |
| [hereditary-differences](hereditary-differences/comparator.json) | 2 | 4,414 | `73b364dcff78a4752d8da887890048794b44bdc7d93c8678266b8a3879d2c400` |
| [labeled-rooted-tree-reconstruction](labeled-rooted-tree-reconstruction/comparator.json) | 4 | 19,296 | `7a3864ff9da7049817a41a914dc547f0a2abaa2e69577c99b1df87b46ec5a25c` |
| [zero-padded-dictionaries](zero-padded-dictionaries/comparator.json) | 1 | 4,148 | `3df9ae93b318c0df695f23fbec8ad0f3285cf363116182d9ce34d9f4691657ef` |
| [composition-cuts-and-switching](composition-cuts-and-switching/comparator.json) | 3 | 8,754 | `946d0d1ad786fa9031237555ef44853e20d322f3757f72703934437dd7123510` |
| [finite-data-relu-nonattainment](finite-data-relu-nonattainment/comparator.json) | 2 | 11,886 | `3bed591fb5d9ee762f0cfcaa2942abaeec10d2ede41eb83160ca77318af69310` |
| [fence-ideal-homomesy](fence-ideal-homomesy/comparator.json) | 2 | 684 | `817dbc1cfcb126fd07cd96248b3d4f0267a0d5185d64dc5ab8066e1d959e70d9` |
| [vertex-deletion-constraint-rank](vertex-deletion-constraint-rank/comparator.json) | 3 | 14,580 | `9272ffb7416c965ce230662183b5f3e4227a33557df715be03a6d2b11ba12051` |
| [measurable-dilworth](measurable-dilworth/comparator.json) | 3 | 32,346 | `f5c167004a360762e0a4c5ca0812d777cda0f668f8fa0365bdd8d1f8504a7f50` |
| [ur-substitution-counterexample](ur-substitution-counterexample/comparator.json) | 2 | 7,182 | `388a7280028e17fc142b498d361921fe76f80a74abc5711c5624b8b91f95c073` |
| [cyclic-circuit-propagation](cyclic-circuit-propagation/comparator.json) | 3 | 758 | `da125d5cb741dae7d4051309e14d22476f22c86173113601e5973bb322d07154` |
| [series-parallel-indistinguishability](series-parallel-indistinguishability/comparator.json) | 3 | 6,872 | `168729325a9dc4763774bdc4bac0ed3becdd0b26b1ccbee0b0cdf117ada14e0c` |
| [detecting-bell-colour-surplus](detecting-bell-colour-surplus/comparator.json) | 3 | 2,684 | `44be90d22c382638ac1c81eafbfa933063b1c2231681fd6d5e62b8e51cc24539` |
| [orientation-deck](orientation-deck/comparator.json) | 5 | 21,666 | `5bf4eb24819f3a38406b0ec013eab8df1742ca4f03f7e1ab0a8863926a4f99ae` |
| [one-bit-private-simultaneous-messages](one-bit-private-simultaneous-messages/comparator.json) | 1 | 16,230 | `11807f3ffb0cbdecfe1f92e6027d442559180c331fa0e073e221f3f1d09a86b8` |
| [dense-presentations-frucht](dense-presentations-frucht/comparator.json) | 5 | 5,045 | `a6b90102bb904dba9a35c8f58a8afc66b1f1fb18887d2bc4663a4017adce7165` |
| [simultaneous-cograph-saturation](simultaneous-cograph-saturation/comparator.json) | 5 | 2,984 | `f069adb30e011b31f979247f820c6f31753b1d06ff953e7a81d7204638d7e3e3` |
| [choiceless-ramsey-arity](choiceless-ramsey-arity/comparator.json) | 2 | 6,051 | `10ea03da4f2e4ec4300f73915e0ca4ac80f85e942f4096edea7c77461b98ad8d` |
| [ideal-own-limit-set](ideal-own-limit-set/comparator.json) | 2 | 6,914 | `6f9e80b7a52625f1b00228785e61a593f576a57cefe3d8187c62bddf6be4e7a7` |
| [partial-lookup-width](partial-lookup-width/comparator.json) | 2 | 4,396 | `ceb70b8dba2287b2c38dd13b3d9f0f3fd09b66f90a14c2d67cfd71d5554f6712` |
| [affine-switch-joins](affine-switch-joins/comparator.json) | 2 | 8,011 | `28e374d781657441ce41b70e902e4e858ba5ce63f641cfdc907d3ac14dddfdfc` |
| [width-one-quotient-fibers](width-one-quotient-fibers/comparator.json) | 2 | 7,055 | `ad39e318044d16fc76d499588ba8517ce9c9378fcca8911071531f7088a7f2b8` |
| [memoryless-generation-jumps](memoryless-generation-jumps/comparator.json) | 3 | 6,146 | `2a81f0efb9440661e133c246885a00cdab031412f018f7742c6257f05d5c8a1d` |
| [coincident-power-sums](coincident-power-sums/comparator.json) | 3 | 4,042 | `ad8f5012764f9058ffbe40b044479ea709cf0767caa487c9570dd4b7d3a0b32d` |
| [metric-oracle](metric-oracle/comparator.json) | 2 | 16,040 | `45cd77cf192359527d647830070e368c5d62e1dc46d51dbf1158db57e87f7895` |
| [ideal-psm-prime-alphabets](ideal-psm-prime-alphabets/comparator.json) | 1 | 7,884 | `fbfbb56e69044167d8a294891d4ac8f3e27b83fc12191ae5c66064acd89ffba1` |
| [vanishing-noise-budget](vanishing-noise-budget/comparator.json) | 3 | 6,110 | `4f73489f1661157ae422cf3e0b8c6fd9526fdde7bf6b0e4880ef7eb4d404e856` |
| [tamari-orbit-homometry](tamari-orbit-homometry/comparator.json) | 2 | 1,744 | `20a541c63759142559622da5164c70ea174e7fa2b5c2fad668691f7acc65642a` |
| [pareto-generation-orders](pareto-generation-orders/comparator.json) | 3 | 4,005 | `18db08ba29f0a2363f37ac402a763031e2247950b2ce971a19db71c729c05b8b` |
| [relu-transversality-at-infinity](relu-transversality-at-infinity/comparator.json) | 3 | 9,430 | `766ce1e5e64a3c5b9248b560d2ca2111e298655e065f27564a886999e34ceca2` |
| [threshold-poset-quasisymmetry](threshold-poset-quasisymmetry/comparator.json) | 2 | 4,948 | `1fd00d3db08243c103b165910e577c453280abd3236d2460603a17a32b86c543` |
| [bohr-support-test](bohr-support-test/comparator.json) | 3 | 35,993 | `384731b63c8eb7cc16b9479385c4e449b74780b4fb1ff293f8ba54562423fffc` |
| [analytic-limit-points-schemes](analytic-limit-points-schemes/comparator.json) | 6 | 16,124 | `918237fe559160b0039b72f409252a6009fdb59faea85ad118b5fe8bc92cf7d5` |
| [stable-refinement-counts](stable-refinement-counts/comparator.json) | 3 | 7,135 | `51041be656900c85d805d92fffae64fe6580461d2baad77980b66b85022beba3` |
| [subtree-joint-invariant](subtree-joint-invariant/comparator.json) | 2 | 6,171 | `9c734771e66ea64a39f6cb7e8eef8a2438739c84b19d3cf4240f2c3bad79f2a0` |
| [agnostic-compactness-gap](agnostic-compactness-gap/comparator.json) | 3 | 47,237 | `2c80f367f4d73073f0f9433924e15f72eea477589c8f38ad439748cff7857a34` |
| [distinguishable-trace-palettes](distinguishable-trace-palettes/comparator.json) | 2 | 7,189 | `56fe55819dec29eb722278413bb3015a9c85bd2d38c60f10b018ff1a1c78e973` |
| [mixed-caterpillar-positivity](mixed-caterpillar-positivity/comparator.json) | 2 | 6,733 | `14679689393f7ebe21580310f3a3d2882fbc41dcdf1a664a9eb53b4a50b09d05` |
| [relu-activation-rank-gap](relu-activation-rank-gap/comparator.json) | 3 | 18,536 | `a9b90c793b43b87678374e13ab6a12154cb92caa127b4654d6273517538fa815` |
| [square-count-and-tree-degrees](square-count-and-tree-degrees/comparator.json) | 4 | 6,602 | `4ffc1845ff4898990fec5a62434f0790787978e1a15bfac680a8b37fd3346f2d` |
| [fair-series-parallel-obstructions](fair-series-parallel-obstructions/comparator.json) | 3 | 3,059 | `b04f345576bd5e64562d0fd2394335a0cf6f3c55c96c7f12408be7aa45c41404` |
| [projective-shuffle-majority](projective-shuffle-majority/comparator.json) | 2 | 6,406 | `8d2186326b3aebc742aec221fcf89494b4e5ea305d01532d0cc8c7d62f3601fd` |
| [overlapping-representation](overlapping-representation/comparator.json) | 3 | 26,472 | `bd6e0d212019ff83616357bdcc8ba1a7ec171ec9f67eeff5ea0e51ef5b5dcf73` |
| [multivariate-output-attainment](multivariate-output-attainment/comparator.json) | 3 | 15,600 | `39d97d027319f492c8ff768e2b8c3e097b201fc3d647a2701b5cb1b7b10030f4` |
| [summable-restrictions](summable-restrictions/comparator.json) | 2 | 17,151 | `3a9b5efefbed398f0d3ee1181c76cf54ca61042fec44012f1adbfe2fd2cfa59b` |
| [granular-synchrony-recognition](granular-synchrony-recognition/comparator.json) | 4 | 5,461 | `0021ba6c958034ddf4b3c3285097af1bfb859e277ded03c0f630063bd878fa7d` |
| [metric-scales](metric-scales/comparator.json) | 3 | 9,398 | `8d58a74cb260337245af9d8c04117d78c6df3e725c57d6d77e2219747cdba7d6` |
| [single-lamination-disk](single-lamination-disk/comparator.json) | 2 | 2,500 | `39eebee181a93f279f61a3ca37227ed2f6a3043af1424df24d12387a3c730b31` |
| [universal-planar-spectrum](universal-planar-spectrum/comparator.json) | 3 | 6,183 | `d6815237a670b3a3468c2f3bb417d1d3b2c8c781335238c1a67156dc325634e6` |
| [promise-compactness-ultrafilters](promise-compactness-ultrafilters/comparator.json) | 3 | 3,339 | `8c4206ace9dcca8a52d4a7acae23ae00d4dcdb0f4b71757b9394ed1e910c1343` |
| [relu-pattern-rank-generators](relu-pattern-rank-generators/comparator.json) | 3 | 16,796 | `acd98fce9bd3b9182d18b1eb30d66f62d7dfb030d0ab04e2b98fa0d174ba968e` |
| [monotone-set-universality](monotone-set-universality/comparator.json) | 3 | 14,180 | `15df134c6e3c3d6153b913f81acbd7f68718dc0177cbd2718b986b05207ca20d` |
| [finite-targets-tuple-dicolouring](finite-targets-tuple-dicolouring/comparator.json) | 3 | 6,858 | `97e9e8852b30c7397cf7f975674b0f2b30f437d3007f5d8b805a0f04a88eebc0` |
| [ramsey-progressions](ramsey-progressions/comparator.json) | 3 | 9,510 | `1aee8f5685c8497546e28b10aac79a61bca75921c2c5d14741126d8625007d00` |
| [bounded-countable-choice](bounded-countable-choice/comparator.json) | 4 | 6,998 | `64d6532e8253c989ac313505f9b90e8210cb3eaf39627f22d0332fbe79bb6c4a` |
| [cyclic-quadratic-nonlinearity](cyclic-quadratic-nonlinearity/comparator.json) | 2 | 5,853 | `9484c3c4d41957800656dcef1ef962dde700ca5cb99cd5a729adf7100bd2f94f` |
| [path-feedback-tournaments](path-feedback-tournaments/comparator.json) | 3 | 6,281 | `83a93e3119cfadfe9ea455ace92908e0880a76857a2d448e9a5ed08271b4ef9a` |
| [noisy-mistake-time](noisy-mistake-time/comparator.json) | 2 | 16,836 | `fd3629209c15a47b4af34689ecabd6ee723a7b9bbced9dc625dbb38194a02438` |
| [tian-cone-sign](tian-cone-sign/comparator.json) | 3 | 26,459 | `34941db32d99f8d2becd19cac98bb3eefd59cada003504cdd560fb41ea931f36` |
| [kromatic-bridge](kromatic-bridge/comparator.json) | 4 | 7,595 | `bcc3a5f926339630c1504783e69ea283a14ad4907845108947954efa436ca9af` |
| [intersection-resistance-separation](intersection-resistance-separation/comparator.json) | 3 | 13,789 | `aa53c31f3688ce3f179b55568d1f0fe89c93266d7bf35b7d3c34d69ee323ae55` |
| [foatic-telescoping](foatic-telescoping/comparator.json) | 5 | 5,545 | `ab0474b0834cbc75d55fdaa9cd03540914853ef1239b3ecce222be07648f7c48` |
| [effective-contrastive-witnesses-sharp](effective-contrastive-witnesses-sharp/comparator.json) | 5 | 6,322 | `3192ab03dd6a2a6c64022592ddf19ddf3205d9c15ed135c1c555d54fe7ef946f` |
| [total-variation-representation](total-variation-representation/comparator.json) | 3 | 16,946 | `9d321273b5c418ed1f3244dbe5e2d5519da28604a1757045c19dc4163f47f3a1` |
| [weightwise-corrector-order](weightwise-corrector-order/comparator.json) | 3 | 10,310 | `a98692a5fe3379fe621796df5d69850e82890d80a88471f0e31886fc194d6cfd` |
| [splitting-busy-beaver-finite-colors](splitting-busy-beaver-finite-colors/comparator.json) | 3 | 4,774 | `b6008d9bb8fa0ea5d36e810b264aa0c11c3feabe265bf4915cfec9158944ea18` |
| [conditional-disclosure-noise-bound](conditional-disclosure-noise-bound/comparator.json) | 4 | 18,072 | `5225d0166d384ae7376155f0e069f7947e3ccb438795e52a4998ff66b178f46b` |
| [opposite-relu-pairs](opposite-relu-pairs/comparator.json) | 3 | 14,661 | `cd7ab6d735e4e84adb2a68068d9ffec75722cb113799de1a98249e3a2cf87fdd` |
| [universal-schur-coefficients](universal-schur-coefficients/comparator.json) | 3 | 9,050 | `463864d38d05923c5dfca4daac191c62249b4c0f01c9d58aa31a5033403c44a4` |
| [adversarial-risk-nonattainment](adversarial-risk-nonattainment/comparator.json) | 3 | 41,629 | `e552b11edc2bf68fc8d9dad6fa8b4a303816c47c336e82c993d7fdd5b5b57565` |
| [hajnal-products-without-choice](hajnal-products-without-choice/comparator.json) | 5 | 8,373 | `73af5f3c754345c5583fbed93a1de38e2a263e666babc474c9e00fb770267d73` |
| [gaussian-completion-law](gaussian-completion-law/comparator.json) | 3 | 29,153 | `3d07d53a040931897601d3bda73f0429c35cb9c1378e0e9f74fdebfbf56a1efe` |
| [mean-field-dirac-law](mean-field-dirac-law/comparator.json) | 3 | 38,121 | `2915fd055f63ea08b2bab27b146cafb868b79caccf30ea706ceab74bd8984843` |
| [iid-contrastive-identification](iid-contrastive-identification/comparator.json) | 4 | 28,576 | `bdcdbd63fcb31a50ef8dfa39c131a87dc75cc5f045e15ab5e4e6ae172d637333` |
| [relu-curvature-normalization](relu-curvature-normalization/comparator.json) | 3 | 46,497 | `5033c8a3a44bce900b2c8d82bbfccf0b7e005364359a31907cbbe29ec8ee69ff` |
| [choice-at-omega-one-every-finite-size](choice-at-omega-one-every-finite-size/comparator.json) | 4 | 13,542 | `00be64e0919964beb820eff6a47a13bb42098025e42f753af1fc2841db48e7ed` |
| [power-set-rigidity-descent](power-set-rigidity-descent/comparator.json) | 3 | 8,195 | `1357ad07ec16077a9f4b3e85b94ac2cc5b7470ca64384fc6b0c870a38ffb251d` |
| [spherical-cross-entropy-rate-pair-lower](spherical-cross-entropy-rate-pair-lower/comparator.json) | 2 | 39,797 | `d3f77fb66bd37f43c799b180b527e8c8ceac4d3ba4bc80c11dc30a80b31b289b` |
| [labelled-model-counts](labelled-model-counts/comparator.json) | 4 | 42,209 | `65470edaf36172cf98d3a840cf1868ff7e50ad6611b8b4ce692f536fd714d4f7` |
| [computable-trivia](computable-trivia/comparator.json) | 5 | 9,870 | `aa3f42173eb937829ad2bb07ff3c19fac6f5f16ef1fb7335adaf5116cb64bc5d` |
| [amorphous-binary-symmetries](amorphous-binary-symmetries/comparator.json) | 3 | 7,998 | `0cd8c288455d59ddcb16cbd85fa24ac7ce64580c4b52011a4991ebea57eee1b5` |
| [surface-map-cliques](surface-map-cliques/comparator.json) | 2 | 18,467 | `31587cfd798a06cc5ccd8ebb6700a8711f4241b0938ef0fa5ec8d62aa4302bbf` |
| [shrinking-privacy-identification](shrinking-privacy-identification/comparator.json) | 3 | 47,026 | `397a89a08e2b4142f161aa30579726f1f4bca2477358477b05b1cba4c493e76b` |
| [tree-antichain-choice](tree-antichain-choice/comparator.json) | 3 | 7,917 | `18f8c0ee83e755926dd9f340ca384caba1bea0f3c5995c2e73cfbbc0311ef231` |
| [relu-two-block-membership](relu-two-block-membership/comparator.json) | 3 | 22,722 | `592365175a4c53886e92861406770b9bb61d36403f6f055b79a50bb5732662c4` |
| [abelian-refinement-density](abelian-refinement-density/comparator.json) | 5 | 19,783 | `690bd39e1c69bb7f3bcd626444bd01d8aa5bd2142863eed6f277cbeb819a9df0` |
| [efficient-generation-context-free-pairs](efficient-generation-context-free-pairs/comparator.json) | 1 | 14,138 | `e6978784d198b873c9e925551fb2c4f651f8ddbe2dfffe5d0eeea37d5dea0500` |
| [random-granular-synchrony](random-granular-synchrony/comparator.json) | 4 | 16,825 | `d170d5766af507cda7733ad94203e39d622e9af60691fbaa7825660c7cbdffd9` |
| [finite-automata-generation-complexity](finite-automata-generation-complexity/comparator.json) | 3 | 9,388 | `18822fdc579d19c88ec1316daf2210fa9a77d3a179bfbfbc901064d7b574a982` |
| [interior-density](interior-density/comparator.json) | 6 | 36,845 | `01e7a6eb39eb371b08be74b02f6e8bc4d9158d3f96392639da9724938392f186` |
| [sparse-mask-poisson](sparse-mask-poisson/comparator.json) | 3 | 41,591 | `39c05f0c2e7420cd0080acf36817ece2b63722f391a55b9e48043d4b26255fea` |
| [parking-excedances](parking-excedances/comparator.json) | 4 | 47,519 | `7e8f74b1847fcb17e7d2335cba51b1971a53bdab9768e64893de7397e118eede` |
| [deep-nonclosed-realizations](deep-nonclosed-realizations/comparator.json) | 2 | 12,991 | `bc3d458039cba5688ed0995396dec2e8a89e27905f0f13e7ad407f7080e4fbef` |
| [ordered-choice-dilworth](ordered-choice-dilworth/comparator.json) | 1 | 790 | `11427e09867f508681f8e6c03b15ee9c38dac73fdc7c90f6f0f5537c1c37d89d` |
| [generic-sparse-network-witnesses](generic-sparse-network-witnesses/comparator.json) | 2 | 36,274 | `867146737de610f08e2c5c94e89197e4be787e868ed259da466fc39718ff5bea` |
| [hereditary-rigidity-reals](hereditary-rigidity-reals/comparator.json) | 3 | 16,806 | `857538a0276ec48252daf4d2caee555026c3b8ea4a6968796c1e6f62bbfc492f` |
| [ordered-partial-assignments](ordered-partial-assignments/comparator.json) | 2 | 4,323 | `bad3391de4076ab66dcce2f885a0ec37251bad989a99bf84bb407f12d04efd8f` |
| [lazy-beaver-runtime-spectrum](lazy-beaver-runtime-spectrum/comparator.json) | 5 | 15,070 | `1e2cc46447a6b5932257ada1b08cb2281ee4ead907479877fa08819d563ee782` |
| [three-summand-hindman](three-summand-hindman/comparator.json) | 4 | 7,520 | `b0d2c68bd53ce0f8eb4b819103bf64ea9fa1d981f3ced826c41c958f2b1450c1` |
| [prefix-free-busy-beaver-advice](prefix-free-busy-beaver-advice/comparator.json) | 2 | 10,039 | `21f40e2790eaaf2a5ee59673fecac80d1ec5dd4b5d7ab91de3dc6f3b2e4a1960` |
| [canonical-pairs-versus-higher-arity](canonical-pairs-versus-higher-arity/comparator.json) | 4 | 6,562 | `4d0fffcfc193113b01410e413b184fe7f81bd5b0b824ad12771407e4de0dd865` |
| [wide-relu-graph-separation](wide-relu-graph-separation/comparator.json) | 4 | 34,378 | `7acc542c9ab39a3e2fc6e94b4df0d64fc568708ef46e323c9417bd5b4039ba60` |
| [canonical-pairs-versus-higher-arity-public-triples](canonical-pairs-versus-higher-arity-public-triples/comparator.json) | 2 | 8,067 | `6f90907f57ac17cecd3ca4d9b7de3433fa76b0e44ca5cdf0a4b9f61a9f7ecc5a` |
| [lehmer-rotation-patterns](lehmer-rotation-patterns/comparator.json) | 6 | 7,224 | `a40e77cfce8d4a8c57c4cb5daa4f863f263d31b2ad5f0159083b25b1e4305735` |
| [choice-and-distinguishing-colorings](choice-and-distinguishing-colorings/comparator.json) | 3 | 6,724 | `33545dda84340e813f2104fd37a013a89e26fc1660ce890833c1739e67a235a2` |
| [random-graph-independence-roots](random-graph-independence-roots/comparator.json) | 3 | 47,698 | `c6234cfc50fcf679f5d201800200a030c8cb815d57cd2e21e8588cead116c2c6` |
| [singular-gas-cold-profile](singular-gas-cold-profile/comparator.json) | 3 | 40,931 | `38df67cc3bbb8b5e97cad226ce83a7a79bdfd26c8fcfb6bce9e0a718d9c241cb` |
| [unlabelled-fragment-counterexample](unlabelled-fragment-counterexample/comparator.json) | 2 | 11,455 | `62e83f93c9b933e8c7c7fb55b9de7b0362af8093a0834590483dc70e243aad9b` |
| [attention-density-fourth-mode](attention-density-fourth-mode/comparator.json) | 3 | 35,375 | `2a346f3609ab66ff97eb16987364b719bf08002f20276a735a45058eba904f16` |
| [type-d-interlacing](type-d-interlacing/comparator.json) | 3 | 18,879 | `c9d01bd80dfbdf3d964c57ee77216150b7bf19479e414ad682704f439a8c46d9` |
| [multiweighted-partition-polynomials](multiweighted-partition-polynomials/comparator.json) | 3 | 12,539 | `36bf6634044bf93088eb1a0d1ace8c8ba525a6cbbaa86d0a2f70f8361b443253` |
| [deep-linear-balance-completeness](deep-linear-balance-completeness/comparator.json) | 6 | 42,450 | `7af31c0fdf2b52ba235a6853103e31a36469e5470a90d6b43cc62291e042ab3a` |
| [gaussian-attention-limit-rank](gaussian-attention-limit-rank/comparator.json) | 3 | 40,455 | `908948405510934b7299d70dc77b542e075a16dc8c4e2125e54df1d1b1304c8d` |
| [labeled-composition-limit-law](labeled-composition-limit-law/comparator.json) | 1 | 21,319 | `2ef385828d1587491b2a84ee2b651aa7b9fdbe75e90a6eda5d1f4bc5ede89cd8` |
| [rainbow-ramsey-choice-models](rainbow-ramsey-choice-models/comparator.json) | 3 | 5,565 | `ab3b598dd040daa327f034300b91bca83c449f2373ff7bbeb83bcbe3219c2833` |
| [rainbow-implies-konig](rainbow-implies-konig/comparator.json) | 3 | 7,820 | `be5c01c8e69f61dbadd949f4cedbda899de01fdfa84063ddef9bb78379fe0c74` |
| [domination-cobipartite-obstructions-enumeration](domination-cobipartite-obstructions-enumeration/comparator.json) | 6 | 6,744 | `bac96b95ad467664bc4dc54a3c0c56c30db7c4dde4b110104bd939430f7c03dd` |
| [mso-caterpillar-forests](mso-caterpillar-forests/comparator.json) | 4 | 23,075 | `189d211f7dcfc88a84e65243a900d55e7f1cd377ba67db86472ef8eef83a36c8` |
| [relu-local-fibers](relu-local-fibers/comparator.json) | 2 | 33,681 | `2e454c4b96fc1fa4b7a870900934b34b31cbd1e22b7307d54903a158d7e52891` |
| [multibracketed-lie-characters](multibracketed-lie-characters/comparator.json) | 6 | 17,440 | `5257216bf0e69a804a35161f2d4cca4af0c8bce8a8812370b5927683819a6ba3` |
| [edm-countable-unions-permutation-model](edm-countable-unions-permutation-model/comparator.json) | 5 | 9,789 | `786d0688811dc675fea5ddb7b0066417919035ee5c3550f8fe7e6b42e0936752` |
| [continuous-transition-saddles](continuous-transition-saddles/comparator.json) | 5 | 37,011 | `781a7776f078e405f40ae946062a6df3cce40951e157151c92b3f97e7772c637` |
| [three-gaps-in-graph-limit-laws](three-gaps-in-graph-limit-laws/comparator.json) | 4 | 45,516 | `a2e0a97d2657481c30e81e1aa66cfba646e4b6cc5a5b566673e5ede175b0f93a` |
| [pendant-distance-parity](pendant-distance-parity/comparator.json) | 2 | 6,402 | `c5d291dc7b9885c4a9cad4ae9e15eb586a0283de0a48f39951c5c41c621c5fb1` |
| [monotone-factorization-flip-number](monotone-factorization-flip-number/comparator.json) | 2 | 7,054 | `06053758830132baeb5591d1cbe650edc23b2c993659eeb57fccf0a6294b01e7` |
| [curvature-diversity-limit](curvature-diversity-limit/comparator.json) | 4 | 16,080 | `5d94d8ae062fb87970367a02197afa201320e12569ac586f6cd36d9caa854f43` |
| [two-observation-report-encoding](two-observation-report-encoding/comparator.json) | 4 | 29,236 | `f959d586f1a8ac8c6cf0498075d741000cfceb61e976124ad475c9bb379b0bb5` |
| [twisted-polygonal-partitions](twisted-polygonal-partitions/comparator.json) | 4 | 27,651 | `4e28c7dbc8e63717d50b251ce729ed229f487d2939cdb14cd27afdf27c14a4c5` |
| [nonseparable-forecast-scores](nonseparable-forecast-scores/comparator.json) | 9 | 27,367 | `617f5150d31d5d24d1ce7f94fa5f0fd77b5a844f5ec0c423c10d783b5790cec3` |
| [bayes-risk-nonlinear-fibers](bayes-risk-nonlinear-fibers/comparator.json) | 6 | 10,846 | `389e5ee6ec55cb10d71f7979546ba5fa12558160b46de314b0315a7ac58ec83f` |
| [local-independent-domination](local-independent-domination/comparator.json) | 9 | 13,681 | `803120e589edecce125702720b2138ba9014119b53fee0aa3b03c323c5fe430f` |
| [atomic-simplicial-depth-inversion](atomic-simplicial-depth-inversion/comparator.json) | 3 | 43,893 | `159970d16b3d70b78e76dfbd233a53c3ce83b797eb3b9593bab8ab2400583875` |
| [lipschitz-magnitude](lipschitz-magnitude/comparator.json) | 4 | 15,657 | `6d7f1a028e802ee4d5d3d79e9b0b206d00fe66eef5f6dc328a8d056a646344b6` |
| [twisted-polygonal-partitions-classification](twisted-polygonal-partitions-classification/comparator.json) | 2 | 35,941 | `e11fd7369b4741cf9693fe3936653745818c157490796010cab07e7f17b1876a` |
| [iid-forecast-extension](iid-forecast-extension/comparator.json) | 4 | 27,921 | `c1d613b4546b90a3ac6899f35fd7ce66efe242da115ce0919f357951729b051d` |
| [triangular-graham-partitions](triangular-graham-partitions/comparator.json) | 2 | 5,553 | `1ef82ef5e8f32c83023ea6064eda31cf128a49a6d36c7cc02af5f2ce144e3e29` |
| [random-density](random-density/comparator.json) | 4 | 36,442 | `08d736313f9b2ab07ab30db63781453020525b19f06d797df2c94ac704a7c7a8` |
| [fragment-system-invertibility](fragment-system-invertibility/comparator.json) | 4 | 37,935 | `7795d5c0f3d20a1b76145e70f85478a84a1fca955455ee4b55675068b21acc95` |
| [unique-tukey-median-off-sample-even](unique-tukey-median-off-sample-even/comparator.json) | 4 | 46,872 | `642e9377e09087a3195f8bf4c377e74aa04c93fc9659e644d55f402c4d319b56` |
| [elliptical-spherical-depth-reversal](elliptical-spherical-depth-reversal/comparator.json) | 4 | 43,937 | `dc2245aaccc458bd8fa1f56d7235829dfcd8c9f0d5f778705864764524968a5a` |
| [adjacent-jump-limit-fixed-radius](adjacent-jump-limit-fixed-radius/comparator.json) | 17 | 29,012 | `92d1a9172cda68ede8cf74a6ad4abd6f182411147e9d53b4be62e8d121b4deb6` |
| [two-connected-graph-zero-one-law-proper-classes](two-connected-graph-zero-one-law-proper-classes/comparator.json) | 21 | 21,991 | `649c74aaf70efe78bb512f5f0babc597de6000c2c8f7547b4e64c0b199234b43` |
| [polygon-boundary-energy](polygon-boundary-energy/comparator.json) | 7 | 49,880 | `1a57513e0549f33542e479505e44a3887693cd9be3957ac4c729b59a0e465819` |
| [elliptical-spherical-depth-monotonicity](elliptical-spherical-depth-monotonicity/comparator.json) | 5 | 48,290 | `a966c58240a1a8a35303d50285301a8f73aa934f08d13b2071f587c7b9bdfa79` |
| [overwide-intrinsic-dynamics](overwide-intrinsic-dynamics/comparator.json) | 7 | 45,277 | `b36c599e861202971c924edb4b3a8f9db86fa8b223c7cd2301bed9b607feb9ac` |
| [transversality-overlapping-simplices](transversality-overlapping-simplices/comparator.json) | 5 | 43,113 | `2e51c6510a2e55ed47ca88a75f032003d08a940d04b789f4beaa07eda040df18` |
| [attention-large-inverse-temperature](attention-large-inverse-temperature/comparator.json) | 6 | 49,057 | `e38cc12c3f3c0a8bb8a520028662ea3d9f20e1319193b6d4a93bfeb7c77cae50` |
| [shortest-interval-complexity](shortest-interval-complexity/comparator.json) | 5 | 48,227 | `439bb2437bed16dccde8bed0f04b5c454c4123a9d31c5bad2d0911d5c5579e3d` |
| [discrete-entropy-of-differences](discrete-entropy-of-differences/comparator.json) | 3 | 14,978 | `192eeeb28364d1370aaaa3d737253718f5d6da0524bec362b2f27a686a031c3c` |
| [triangle-tukey-characterization](triangle-tukey-characterization/comparator.json) | 4 | 43,797 | `80274a3991f3f347c64e1490eb835ae6583e46dd6f9ba5259b4eab6605394bed` |
| [magnitude-first-variation-classification](magnitude-first-variation-classification/comparator.json) | 6 | 50,902 | `9094325031057bc8050ad0b16f3922aedd3aab6913c560654887ee9235592d77` |
| [diameter-disk-fifth-origin](diameter-disk-fifth-origin/comparator.json) | 3 | 47,767 | `fbc9b12a7df678a942cffb6625dcf97a493ea0dbadcdf5d2a6ec25d09efb8635` |
| [compact-tractable-one-point-gap](compact-tractable-one-point-gap/comparator.json) | 4 | 30,134 | `06251c586fee26cf59e077cb5170a67844ae7f42bf3b25e8f86cc677764a5a08` |
| [sharp-radius-isotropic-cube](sharp-radius-isotropic-cube/comparator.json) | 3 | 41,546 | `ceb5a4c7fa6f663fccd3f4ad9213ca8a16e9a07d51713d35d6c6dc7996efc381` |
| [information-fluctuation-limits](information-fluctuation-limits/comparator.json) | 3 | 46,834 | `a48e957d32db84d7be627b07841c2c3015ea688fda36847841e3f99fd5f68bf8` |
| [madiman-euclidean](madiman-euclidean/comparator.json) | 2 | 48,650 | `da3745d5a9e8d4db7518579117a65881681a7c942fd16e384aca28a23ec2a7bb` |
| [sharp-radius-density](sharp-radius-density/comparator.json) | 5 | 47,371 | `c7f20877e9e31a7a707fad2e9a47462caa8b1880b8f8b5a6d317264ec50cf9b6` |
| [box-magnitude-inclusion-exclusion](box-magnitude-inclusion-exclusion/comparator.json) | 3 | 36,895 | `4ebcd26f23a4410ba14bc7d0c8297ede9727d134602054354016b8d615a9820e` |
| [madiman-all-exponents](madiman-all-exponents/comparator.json) | 4 | 48,828 | `41f3d6281e60117e284c69fa28a33a6291371702417554665080f0da70873193` |
| [diameter-disk-fifth-maximum](diameter-disk-fifth-maximum/comparator.json) | 3 | 48,574 | `7cd79514ff333e6373fd7c9a63a251d0fd2c832b94e9aaec58f449d2c6744e90` |
| [sharp-radius-all-sections](sharp-radius-all-sections/comparator.json) | 8 | 48,420 | `a0e93546beee9da26ea9cb6117b8ae50c1c8a5b0191f1e0ede6638706a53696e` |
| [diameter-disk-selection](diameter-disk-selection/comparator.json) | 4 | 41,842 | `e040904a3cd2ec38ceb2b7328627431218ea238d430d8eb9303b6c79cfab80b0` |
| [finite-moment-tukey-nonuniqueness](finite-moment-tukey-nonuniqueness/comparator.json) | 4 | 52,873 | `6335bfcc3e61e604d6e5caba16d0c808c0f8ceac64b7d503b5495e412b652826` |
| [probability-simplex-magnitude](probability-simplex-magnitude/comparator.json) | 5 | 48,760 | `0497e902c0c396c8c501ba950dd00d52f1809f9815ae53f8be82d39346a04e4b` |
| [wet-part-natural-density](wet-part-natural-density/comparator.json) | 3 | 46,829 | `bb43f9f248246e07a7136c7fb5fccc7d138b031c29a460e3008d87b8bf14dbf2` |
| [shortest-interval-positive-scores](shortest-interval-positive-scores/comparator.json) | 4 | 50,980 | `40d665c079603908ba0ae86100b8e0d06a19ce403cb9992a92be522c2b0b165a` |
| [heavy-tail-renyi-obstruction](heavy-tail-renyi-obstruction/comparator.json) | 4 | 47,291 | `33afe90d051c43a6d9be1935f975d341e47efea2f29c3bea59bdc58f35cbecd8` |
| [discrete-entropy-of-differences-all-orders](discrete-entropy-of-differences-all-orders/comparator.json) | 5 | 41,397 | `4c92826470afb26b7f1dadea2b634b0b4925832a8082a6729f4f8cee55beac09` |
| [discrete-entropy-of-differences-sharpness](discrete-entropy-of-differences-sharpness/comparator.json) | 4 | 18,359 | `bb10afbb97c568daec41a1d6dfe02f5b19bce7111337a728664d3af38df0a12a` |
| [banach-compact-infinite-magnitude](banach-compact-infinite-magnitude/comparator.json) | 5 | 47,329 | `8dcce80ef56422b9714e2ce686575d8e37637c3ca4119f0ba368d91c9f3fbf12` |
| [box-five-dimensional-trial](box-five-dimensional-trial/comparator.json) | 7 | 46,279 | `258e034fff4cc64d0046f3e083e896de3e725683be8afaa2a356e1f89c01850f` |
| [banach-dimensional-classification](banach-dimensional-classification/comparator.json) | 4 | 59,118 | `9bfb33cc28cdf75431874b8accc1e3ab70617c44f3b1d95ad3b2d5d18f551baa` |
| [profinite-projective-completeness](profinite-projective-completeness/comparator.json) | 2 | 18,181 | `bca20fbed9970d24818f53bd2e478e38235043fb8c83e12be05be21ba517a056` |
| [profinite-graph-interpretation](profinite-graph-interpretation/comparator.json) | 6 | 7,346 | `efe1ae049f267d08654baeec02b4e8aba48f4b618c5f86754d87cdbe375563c8` |
| [information-limit-realization](information-limit-realization/comparator.json) | 3 | 39,303 | `644ea8714c183cf0ba358f6ee655ec7bf94a8c791235f641ccd62b9d29446eb6` |
| [probability-simplex-interpolation](probability-simplex-interpolation/comparator.json) | 2 | 48,769 | `37b63436a3ed2c753a641a5dc6036f1a1441362e48e5c92b45716c3a8b9c8ddb` |
| [profinite-vietoris-completeness](profinite-vietoris-completeness/comparator.json) | 2 | 19,061 | `f040036dad3cccd09c686e02e9048f059b721bcb66dd47c9e749b799dd8f47d6` |
| [radial-mixtures-kneser-poulsen](radial-mixtures-kneser-poulsen/comparator.json) | 4 | 47,402 | `6bc72661092b94117e0968ddc5d8dbfccef0f6b0d4e25f0636f9dec96d6a6d80` |
| [wet-part-logarithmic-density](wet-part-logarithmic-density/comparator.json) | 3 | 42,912 | `aec9d68696073d517f764e94011cb6b6ee2f16ad890ba1f3e3300b3c774f5072` |
| [box-inclusion-exclusion-counterexample](box-inclusion-exclusion-counterexample/comparator.json) | 3 | 55,689 | `c5acc0e030707a6ef6ca526c8b996a2308e6be2c488bc3329c12fc4786a561bb` |
| [unit-balls-pinched-curvature](unit-balls-pinched-curvature/comparator.json) | 2 | 43,547 | `f1e1f4f643dd01a6bf509e527e18956a7740d6bca47cbfa42e5bf221f7a6d042` |
| [wet-part-two-circles](wet-part-two-circles/comparator.json) | 5 | 39,532 | `45c98ba2c40279f6d23825ef3581191cbdaab7683ed6f6fba8844c7ea1b845be` |
| [unit-balls-pinched-curvature-hyperbolic](unit-balls-pinched-curvature-hyperbolic/comparator.json) | 4 | 46,668 | `bae166b626dd0477cb35cd40c8df98a5843d19049bd7cc1fdf2b855c3536c7c3` |
| [information-limit-classification](information-limit-classification/comparator.json) | 2 | 52,337 | `a39d277f4d5f6089df3d0844321bd85802dd0df75d5d91a649bcd8591d2a1468` |
| [box-four-dimensional-common-face](box-four-dimensional-common-face/comparator.json) | 2 | 53,013 | `0226084818c425dccb819998f67b60f8d89111b7fa6c491ec12f7e3629acab42` |
| [profinite-computable-truth-degree](profinite-computable-truth-degree/comparator.json) | 3 | 7,884 | `43f4d690205e24f1a6ea11131b1a8fd4252f9b121a159eff87be0fe5db94cf59` |
| [information-extremal-variance](information-extremal-variance/comparator.json) | 3 | 50,482 | `aef53486ff134b966e63bb8f77f64c14f343f1c443b6dd52d91240cde3d55e33` |
| [renyi-sharp-power-cutoff](renyi-sharp-power-cutoff/comparator.json) | 2 | 44,292 | `705d73dc81cf4738fea736a8e530068a2ccda149e57db59ec5b8670ac3f8276e` |
| [finite-magnitude-collapse](finite-magnitude-collapse/comparator.json) | 4 | 39,753 | `83bef5f93a662f47c08e901b90858e6510bed58fc5bc359d4fc75a244285d741` |
| [geodesic-induced-quasinorm](geodesic-induced-quasinorm/comparator.json) | 4 | 39,005 | `498a2a9f397a50ae0dce6258fd93284108b08d460d224dd48bf7a2774451033f` |
| [graph-centered-ball-shattering](graph-centered-ball-shattering/comparator.json) | 1 | 34,892 | `272a6c2c99ba9429b04193ae3bdebfb76655cc7de9b43d1657a01ec97b044a8e` |
| [lens-median-breakdown](lens-median-breakdown/comparator.json) | 3 | 36,736 | `69b1112efab9c0137926aecbc23f0b98e21df02d02cadddf29f1745f8e53c820` |
| [hyperbolic-quotient-ball-capacity](hyperbolic-quotient-ball-capacity/comparator.json) | 8 | [47,683 in shared export](verified-groups/68e0aaaac0a9c730258e14b26087299a9b0f095a142747c80dafce546af38f8f.json) | `0c2d7dc698bb5958c1440901e348ea9ef52e23407907fb98f1b40e05a0ca0120` |
| [affine-compactness-positive-full](affine-compactness-positive-full/comparator.json) | 1 | [47,683 in shared export](verified-groups/68e0aaaac0a9c730258e14b26087299a9b0f095a142747c80dafce546af38f8f.json) | `0c2d7dc698bb5958c1440901e348ea9ef52e23407907fb98f1b40e05a0ca0120` |
| [halfspace-vc-smooth-surfaces-hyperbolic](halfspace-vc-smooth-surfaces-hyperbolic/comparator.json) | 3 | [47,683 in shared export](verified-groups/68e0aaaac0a9c730258e14b26087299a9b0f095a142747c80dafce546af38f8f.json) | `0c2d7dc698bb5958c1440901e348ea9ef52e23407907fb98f1b40e05a0ca0120` |
| [resistance-adjacency-quadratic-lower](resistance-adjacency-quadratic-lower/comparator.json) | 3 | [47,683 in shared export](verified-groups/68e0aaaac0a9c730258e14b26087299a9b0f095a142747c80dafce546af38f8f.json) | `0c2d7dc698bb5958c1440901e348ea9ef52e23407907fb98f1b40e05a0ca0120` |
| [hausdorff-gauge-profile-cardinality](hausdorff-gauge-profile-cardinality/comparator.json) | 5 | [47,683 in shared export](verified-groups/68e0aaaac0a9c730258e14b26087299a9b0f095a142747c80dafce546af38f8f.json) | `0c2d7dc698bb5958c1440901e348ea9ef52e23407907fb98f1b40e05a0ca0120` |
| [signed-distance-equilibrium](signed-distance-equilibrium/comparator.json) | 3 | 47,548 | `39921fe645ee5514d95a170d0675b653ea96ea440614ef2f61c96799ea25d226` |
| [sharp-moment-spatial-quantiles](sharp-moment-spatial-quantiles/comparator.json) | 3 | [56,843 in shared export](verified-groups/090a6dc6ee99e4a9b0dd609ab85de52333a75ff9fb9fe2d7d195d0cadb914ac5.json) | `5ed6968f3200f08ccdde4f93f99a403cfc3cb1b2500bba171bd5fbe2a73eb775` |
| [axiomatic-diversity](axiomatic-diversity/comparator.json) | 11 | [56,843 in shared export](verified-groups/090a6dc6ee99e4a9b0dd609ab85de52333a75ff9fb9fe2d7d195d0cadb914ac5.json) | `5ed6968f3200f08ccdde4f93f99a403cfc3cb1b2500bba171bd5fbe2a73eb775` |
| [affine-compactness-obstruction](affine-compactness-obstruction/comparator.json) | 2 | [56,843 in shared export](verified-groups/090a6dc6ee99e4a9b0dd609ab85de52333a75ff9fb9fe2d7d195d0cadb914ac5.json) | `5ed6968f3200f08ccdde4f93f99a403cfc3cb1b2500bba171bd5fbe2a73eb775` |
| [finite-sample-magnitude-discontinuity](finite-sample-magnitude-discontinuity/comparator.json) | 2 | [56,843 in shared export](verified-groups/090a6dc6ee99e4a9b0dd609ab85de52333a75ff9fb9fe2d7d195d0cadb914ac5.json) | `5ed6968f3200f08ccdde4f93f99a403cfc3cb1b2500bba171bd5fbe2a73eb775` |
| [resistance-adjacency-quadratic-upper](resistance-adjacency-quadratic-upper/comparator.json) | 2 | [56,843 in shared export](verified-groups/090a6dc6ee99e4a9b0dd609ab85de52333a75ff9fb9fe2d7d195d0cadb914ac5.json) | `5ed6968f3200f08ccdde4f93f99a403cfc3cb1b2500bba171bd5fbe2a73eb775` |
| [halfspace-vc-smooth-surfaces](halfspace-vc-smooth-surfaces/comparator.json) | 2 | [56,843 in shared export](verified-groups/090a6dc6ee99e4a9b0dd609ab85de52333a75ff9fb9fe2d7d195d0cadb914ac5.json) | `5ed6968f3200f08ccdde4f93f99a403cfc3cb1b2500bba171bd5fbe2a73eb775` |
| [sharp-ball-body-range](sharp-ball-body-range/comparator.json) | 3 | [56,843 in shared export](verified-groups/090a6dc6ee99e4a9b0dd609ab85de52333a75ff9fb9fe2d7d195d0cadb914ac5.json) | `5ed6968f3200f08ccdde4f93f99a403cfc3cb1b2500bba171bd5fbe2a73eb775` |
| [two-domination-matching](two-domination-matching/comparator.json) | 8 | [61,117 in shared export](verified-groups/535f6ee14874b8064f2e27ffdc0cc742a77ae32e949244c70cbb01f50ba9c4ae.json) | `21034039b68ae9188cae24734e3d8792edcdd6cd3602d9f730de2a5fd80255eb` |
| [square-dupin-region](square-dupin-region/comparator.json) | 3 | [61,117 in shared export](verified-groups/535f6ee14874b8064f2e27ffdc0cc742a77ae32e949244c70cbb01f50ba9c4ae.json) | `21034039b68ae9188cae24734e3d8792edcdd6cd3602d9f730de2a5fd80255eb` |
| [sharp-delannoy-root-interval](sharp-delannoy-root-interval/comparator.json) | 5 | [61,117 in shared export](verified-groups/535f6ee14874b8064f2e27ffdc0cc742a77ae32e949244c70cbb01f50ba9c4ae.json) | `21034039b68ae9188cae24734e3d8792edcdd6cd3602d9f730de2a5fd80255eb` |
| [delannoy-square-real-zeros](delannoy-square-real-zeros/comparator.json) | 3 | [61,117 in shared export](verified-groups/535f6ee14874b8064f2e27ffdc0cc742a77ae32e949244c70cbb01f50ba9c4ae.json) | `21034039b68ae9188cae24734e3d8792edcdd6cd3602d9f730de2a5fd80255eb` |
| [canonical-identification-integral](canonical-identification-integral/comparator.json) | 7 | [61,117 in shared export](verified-groups/535f6ee14874b8064f2e27ffdc0cc742a77ae32e949244c70cbb01f50ba9c4ae.json) | `21034039b68ae9188cae24734e3d8792edcdd6cd3602d9f730de2a5fd80255eb` |
| [homothet-vc-lower-bound](homothet-vc-lower-bound/comparator.json) | 4 | [61,117 in shared export](verified-groups/535f6ee14874b8064f2e27ffdc0cc742a77ae32e949244c70cbb01f50ba9c4ae.json) | `21034039b68ae9188cae24734e3d8792edcdd6cd3602d9f730de2a5fd80255eb` |
| [flat-torus-ball-vc-bound](flat-torus-ball-vc-bound/comparator.json) | 4 | [61,117 in shared export](verified-groups/535f6ee14874b8064f2e27ffdc0cc742a77ae32e949244c70cbb01f50ba9c4ae.json) | `21034039b68ae9188cae24734e3d8792edcdd6cd3602d9f730de2a5fd80255eb` |
| [strong-log-concavity-halfspace-symmetry](strong-log-concavity-halfspace-symmetry/comparator.json) | 4 | [61,117 in shared export](verified-groups/535f6ee14874b8064f2e27ffdc0cc742a77ae32e949244c70cbb01f50ba9c4ae.json) | `21034039b68ae9188cae24734e3d8792edcdd6cd3602d9f730de2a5fd80255eb` |
| [testing-tukey-contour-smoothness](testing-tukey-contour-smoothness/comparator.json) | 4 | [61,117 in shared export](verified-groups/535f6ee14874b8064f2e27ffdc0cc742a77ae32e949244c70cbb01f50ba9c4ae.json) | `21034039b68ae9188cae24734e3d8792edcdd6cd3602d9f730de2a5fd80255eb` |
| [probability-content-tukey-regions](probability-content-tukey-regions/comparator.json) | 4 | [61,117 in shared export](verified-groups/535f6ee14874b8064f2e27ffdc0cc742a77ae32e949244c70cbb01f50ba9c4ae.json) | `21034039b68ae9188cae24734e3d8792edcdd6cd3602d9f730de2a5fd80255eb` |
| [empirical-entropy-spectrum-fixed](empirical-entropy-spectrum-fixed/comparator.json) | 5 | [64,833 in shared export](verified-groups/81143fe680856554eb88ee4cfb9f860eef209026f99f2ed1a21c77f3eec7689c.json) | `2c6e9f48c4b743cf4d70fa7482d2915fd53b37bc189d02066db63215a1814dce` |
| [metric-depth-curvature](metric-depth-curvature/comparator.json) | 2 | [64,833 in shared export](verified-groups/81143fe680856554eb88ee4cfb9f860eef209026f99f2ed1a21c77f3eec7689c.json) | `2c6e9f48c4b743cf4d70fa7482d2915fd53b37bc189d02066db63215a1814dce` |
| [depth-tested-by-sample-hull](depth-tested-by-sample-hull/comparator.json) | 4 | [64,833 in shared export](verified-groups/81143fe680856554eb88ee4cfb9f860eef209026f99f2ed1a21c77f3eec7689c.json) | `2c6e9f48c4b743cf4d70fa7482d2915fd53b37bc189d02066db63215a1814dce` |
| [quadratic-chart-ball-generalization](quadratic-chart-ball-generalization/comparator.json) | 4 | [64,833 in shared export](verified-groups/81143fe680856554eb88ee4cfb9f860eef209026f99f2ed1a21c77f3eec7689c.json) | `2c6e9f48c4b743cf4d70fa7482d2915fd53b37bc189d02066db63215a1814dce` |
| [proper-escape-completion](proper-escape-completion/comparator.json) | 4 | [64,833 in shared export](verified-groups/81143fe680856554eb88ee4cfb9f860eef209026f99f2ed1a21c77f3eec7689c.json) | `2c6e9f48c4b743cf4d70fa7482d2915fd53b37bc189d02066db63215a1814dce` |
| [negative-density-active-support](negative-density-active-support/comparator.json) | 4 | [64,833 in shared export](verified-groups/81143fe680856554eb88ee4cfb9f860eef209026f99f2ed1a21c77f3eec7689c.json) | `2c6e9f48c4b743cf4d70fa7482d2915fd53b37bc189d02066db63215a1814dce` |
| [log-concave-process-information](log-concave-process-information/comparator.json) | 1 | [64,833 in shared export](verified-groups/81143fe680856554eb88ee4cfb9f860eef209026f99f2ed1a21c77f3eec7689c.json) | `2c6e9f48c4b743cf4d70fa7482d2915fd53b37bc189d02066db63215a1814dce` |
| [magnitude-tree-embedding-dimension](magnitude-tree-embedding-dimension/comparator.json) | 4 | [64,833 in shared export](verified-groups/81143fe680856554eb88ee4cfb9f860eef209026f99f2ed1a21c77f3eec7689c.json) | `2c6e9f48c4b743cf4d70fa7482d2915fd53b37bc189d02066db63215a1814dce` |
| [empirical-entropy-spectrum](empirical-entropy-spectrum/comparator.json) | 5 | [61,603 in shared export](verified-groups/a17556f3a44f0d6e73378a22fdf4e061098cf08175cf5e4f407e2f177d125eb9.json) | `a8d2f92db69e6aa790d1e5ea8e6a88463e8d51c8dec2b36165e9c7ecab087e13` |
| [simultaneous-ramsey-fronts](simultaneous-ramsey-fronts/comparator.json) | 1 | [61,603 in shared export](verified-groups/a17556f3a44f0d6e73378a22fdf4e061098cf08175cf5e4f407e2f177d125eb9.json) | `a8d2f92db69e6aa790d1e5ea8e6a88463e8d51c8dec2b36165e9c7ecab087e13` |
| [simplex-facet-normal-relations](simplex-facet-normal-relations/comparator.json) | 3 | [61,603 in shared export](verified-groups/a17556f3a44f0d6e73378a22fdf4e061098cf08175cf5e4f407e2f177d125eb9.json) | `a8d2f92db69e6aa790d1e5ea8e6a88463e8d51c8dec2b36165e9c7ecab087e13` |
| [microscopic-weighting-distance-test](microscopic-weighting-distance-test/comparator.json) | 5 | [61,603 in shared export](verified-groups/a17556f3a44f0d6e73378a22fdf4e061098cf08175cf5e4f407e2f177d125eb9.json) | `a8d2f92db69e6aa790d1e5ea8e6a88463e8d51c8dec2b36165e9c7ecab087e13` |
| [finite-prefix-randomness-deficiency](finite-prefix-randomness-deficiency/comparator.json) | 3 | [61,603 in shared export](verified-groups/a17556f3a44f0d6e73378a22fdf4e061098cf08175cf5e4f407e2f177d125eb9.json) | `a8d2f92db69e6aa790d1e5ea8e6a88463e8d51c8dec2b36165e9c7ecab087e13` |
| [permutation-quantifier-rank](permutation-quantifier-rank/comparator.json) | 3 | [61,603 in shared export](verified-groups/a17556f3a44f0d6e73378a22fdf4e061098cf08175cf5e4f407e2f177d125eb9.json) | `a8d2f92db69e6aa790d1e5ea8e6a88463e8d51c8dec2b36165e9c7ecab087e13` |
| [hurwitz-root-asymptotics](hurwitz-root-asymptotics/comparator.json) | 5 | [61,603 in shared export](verified-groups/a17556f3a44f0d6e73378a22fdf4e061098cf08175cf5e4f407e2f177d125eb9.json) | `a8d2f92db69e6aa790d1e5ea8e6a88463e8d51c8dec2b36165e9c7ecab087e13` |
| [two-target-relative-density](two-target-relative-density/comparator.json) | 6 | [61,603 in shared export](verified-groups/a17556f3a44f0d6e73378a22fdf4e061098cf08175cf5e4f407e2f177d125eb9.json) | `a8d2f92db69e6aa790d1e5ea8e6a88463e8d51c8dec2b36165e9c7ecab087e13` |
| [meromorphic-euclidean-magnitude](meromorphic-euclidean-magnitude/comparator.json) | 3 | [61,603 in shared export](verified-groups/a17556f3a44f0d6e73378a22fdf4e061098cf08175cf5e4f407e2f177d125eb9.json) | `a8d2f92db69e6aa790d1e5ea8e6a88463e8d51c8dec2b36165e9c7ecab087e13` |
| [colored-comb-cohomology](colored-comb-cohomology/comparator.json) | 3 | [61,603 in shared export](verified-groups/a17556f3a44f0d6e73378a22fdf4e061098cf08175cf5e4f407e2f177d125eb9.json) | `a8d2f92db69e6aa790d1e5ea8e6a88463e8d51c8dec2b36165e9c7ecab087e13` |
| [recycled-simplex-intersections](recycled-simplex-intersections/comparator.json) | 2 | [52,405 in shared export](verified-groups/17627a7ae1ae8ec85587a04a4e7820861da8dab66eb9c6c4892521984a976e7c.json) | `07bc6193ee82f08e7ee4c5e448864e0580186b5eb79ac8955637763214292dda` |
| [directed-growth-hyperfinite](directed-growth-hyperfinite/comparator.json) | 2 | [52,405 in shared export](verified-groups/17627a7ae1ae8ec85587a04a4e7820861da8dab66eb9c6c4892521984a976e7c.json) | `07bc6193ee82f08e7ee4c5e448864e0580186b5eb79ac8955637763214292dda` |
| [directional-quantiles-random-hulls-necessity](directional-quantiles-random-hulls-necessity/comparator.json) | 1 | [52,405 in shared export](verified-groups/17627a7ae1ae8ec85587a04a4e7820861da8dab66eb9c6c4892521984a976e7c.json) | `07bc6193ee82f08e7ee4c5e448864e0580186b5eb79ac8955637763214292dda` |
| [colored-comb-one-color](colored-comb-one-color/comparator.json) | 4 | [52,405 in shared export](verified-groups/17627a7ae1ae8ec85587a04a4e7820861da8dab66eb9c6c4892521984a976e7c.json) | `07bc6193ee82f08e7ee4c5e448864e0580186b5eb79ac8955637763214292dda` |
| [microscopic-moment-decision](microscopic-moment-decision/comparator.json) | 1 | [52,405 in shared export](verified-groups/17627a7ae1ae8ec85587a04a4e7820861da8dab66eb9c6c4892521984a976e7c.json) | `07bc6193ee82f08e7ee4c5e448864e0580186b5eb79ac8955637763214292dda` |
| [reuleaux-equilibrium-transition](reuleaux-equilibrium-transition/comparator.json) | 2 | [52,405 in shared export](verified-groups/17627a7ae1ae8ec85587a04a4e7820861da8dab66eb9c6c4892521984a976e7c.json) | `07bc6193ee82f08e7ee4c5e448864e0580186b5eb79ac8955637763214292dda` |
| [fixed-homomorphism-reconstruction](fixed-homomorphism-reconstruction/comparator.json) | 11 | [52,405 in shared export](verified-groups/17627a7ae1ae8ec85587a04a4e7820861da8dab66eb9c6c4892521984a976e7c.json) | `07bc6193ee82f08e7ee4c5e448864e0580186b5eb79ac8955637763214292dda` |
| [smooth-multiset-exponent](smooth-multiset-exponent/comparator.json) | 5 | [52,405 in shared export](verified-groups/17627a7ae1ae8ec85587a04a4e7820861da8dab66eb9c6c4892521984a976e7c.json) | `07bc6193ee82f08e7ee4c5e448864e0580186b5eb79ac8955637763214292dda` |
| [quartic-pair-ground-states](quartic-pair-ground-states/comparator.json) | 3 | [52,405 in shared export](verified-groups/17627a7ae1ae8ec85587a04a4e7820861da8dab66eb9c6c4892521984a976e7c.json) | `07bc6193ee82f08e7ee4c5e448864e0580186b5eb79ac8955637763214292dda` |
| [riesz-ball-annulus](riesz-ball-annulus/comparator.json) | 5 | [52,405 in shared export](verified-groups/17627a7ae1ae8ec85587a04a4e7820861da8dab66eb9c6c4892521984a976e7c.json) | `07bc6193ee82f08e7ee4c5e448864e0580186b5eb79ac8955637763214292dda` |
| [ramsey-finite-palettes](ramsey-finite-palettes/comparator.json) | 4 | [52,405 in shared export](verified-groups/17627a7ae1ae8ec85587a04a4e7820861da8dab66eb9c6c4892521984a976e7c.json) | `07bc6193ee82f08e7ee4c5e448864e0580186b5eb79ac8955637763214292dda` |
| [growing-schatten-soft-edge-monotonicity](growing-schatten-soft-edge-monotonicity/comparator.json) | 1 | [52,405 in shared export](verified-groups/17627a7ae1ae8ec85587a04a4e7820861da8dab66eb9c6c4892521984a976e7c.json) | `07bc6193ee82f08e7ee4c5e448864e0580186b5eb79ac8955637763214292dda` |
| [prime-cycle-diversity](prime-cycle-diversity/comparator.json) | 3 | [25,905 in shared export](verified-groups/c0dd0da86c0f7d47d5db950ef1886d96b1c9c050612786bffc3b35b115f03a97.json) | `d6c9fc8810c00e93b08e223b7475a08fb92ca69c953686e6b75bb4ef57247f53` |
| [nowhere-dense-ideal-borel-rank](nowhere-dense-ideal-borel-rank/comparator.json) | 3 | [25,905 in shared export](verified-groups/c0dd0da86c0f7d47d5db950ef1886d96b1c9c050612786bffc3b35b115f03a97.json) | `d6c9fc8810c00e93b08e223b7475a08fb92ca69c953686e6b75bb4ef57247f53` |
| [sum-closed-permutation-first-order-law](sum-closed-permutation-first-order-law/comparator.json) | 5 | [25,905 in shared export](verified-groups/c0dd0da86c0f7d47d5db950ef1886d96b1c9c050612786bffc3b35b115f03a97.json) | `d6c9fc8810c00e93b08e223b7475a08fb92ca69c953686e6b75bb4ef57247f53` |
| [directional-quantiles-random-hulls-criterion](directional-quantiles-random-hulls-criterion/comparator.json) | 2 | [58,789 in shared export](verified-groups/7274682d4e881b167044221226df5b692303339b0b0e65fdc3ae5e7faa04c2a7.json) | `0b9d1541bde1845dbd3da0f135e2ce57f1b78fcd5a312dd982b4206d50e9411b` |
| [shevelev-circulant-permanent](shevelev-circulant-permanent/comparator.json) | 3 | [58,789 in shared export](verified-groups/7274682d4e881b167044221226df5b692303339b0b0e65fdc3ae5e7faa04c2a7.json) | `0b9d1541bde1845dbd3da0f135e2ce57f1b78fcd5a312dd982b4206d50e9411b` |
| [taxicab-cube-diversity](taxicab-cube-diversity/comparator.json) | 5 | [58,789 in shared export](verified-groups/7274682d4e881b167044221226df5b692303339b0b0e65fdc3ae5e7faa04c2a7.json) | `0b9d1541bde1845dbd3da0f135e2ce57f1b78fcd5a312dd982b4206d50e9411b` |
| [iterated-marginal-hessian](iterated-marginal-hessian/comparator.json) | 4 | [58,789 in shared export](verified-groups/7274682d4e881b167044221226df5b692303339b0b0e65fdc3ae5e7faa04c2a7.json) | `0b9d1541bde1845dbd3da0f135e2ce57f1b78fcd5a312dd982b4206d50e9411b` |
| [riesz-isolated-outer-sphere](riesz-isolated-outer-sphere/comparator.json) | 4 | [58,789 in shared export](verified-groups/7274682d4e881b167044221226df5b692303339b0b0e65fdc3ae5e7faa04c2a7.json) | `0b9d1541bde1845dbd3da0f135e2ce57f1b78fcd5a312dd982b4206d50e9411b` |
| [finite-prefix-randomness-deficiency-expectation-upper](finite-prefix-randomness-deficiency-expectation-upper/comparator.json) | 6 | [58,789 in shared export](verified-groups/7274682d4e881b167044221226df5b692303339b0b0e65fdc3ae5e7faa04c2a7.json) | `0b9d1541bde1845dbd3da0f135e2ce57f1b78fcd5a312dd982b4206d50e9411b` |
| [fixed-dimension-magnitude-moving-segments](fixed-dimension-magnitude-moving-segments/comparator.json) | 4 | [58,789 in shared export](verified-groups/7274682d4e881b167044221226df5b692303339b0b0e65fdc3ae5e7faa04c2a7.json) | `0b9d1541bde1845dbd3da0f135e2ce57f1b78fcd5a312dd982b4206d50e9411b` |
| [fixed-radius-hyperbolic-shattering](fixed-radius-hyperbolic-shattering/comparator.json) | 4 | [58,789 in shared export](verified-groups/7274682d4e881b167044221226df5b692303339b0b0e65fdc3ae5e7faa04c2a7.json) | `0b9d1541bde1845dbd3da0f135e2ce57f1b78fcd5a312dd982b4206d50e9411b` |
| [gue-schatten-typical-scale](gue-schatten-typical-scale/comparator.json) | 3 | [58,789 in shared export](verified-groups/7274682d4e881b167044221226df5b692303339b0b0e65fdc3ae5e7faa04c2a7.json) | `0b9d1541bde1845dbd3da0f135e2ce57f1b78fcd5a312dd982b4206d50e9411b` |
| [fixed-homomorphism-reconstruction-connected-hosts](fixed-homomorphism-reconstruction-connected-hosts/comparator.json) | 10 | [58,789 in shared export](verified-groups/7274682d4e881b167044221226df5b692303339b0b0e65fdc3ae5e7faa04c2a7.json) | `0b9d1541bde1845dbd3da0f135e2ce57f1b78fcd5a312dd982b4206d50e9411b` |
| [strong-settling-orders-schedule](strong-settling-orders-schedule/comparator.json) | 6 | [58,789 in shared export](verified-groups/7274682d4e881b167044221226df5b692303339b0b0e65fdc3ae5e7faa04c2a7.json) | `0b9d1541bde1845dbd3da0f135e2ce57f1b78fcd5a312dd982b4206d50e9411b` |
| [quartic-ball-density-obstruction](quartic-ball-density-obstruction/comparator.json) | 1 | [58,789 in shared export](verified-groups/7274682d4e881b167044221226df5b692303339b0b0e65fdc3ae5e7faa04c2a7.json) | `0b9d1541bde1845dbd3da0f135e2ce57f1b78fcd5a312dd982b4206d50e9411b` |

The checks used Lean and Mathlib v4.35.0, the NanoDa bundled with that Lean release, and con-ron v4.36.0-rc1 selected by Palomar for this toolchain. [Reproduce the checks](../README.md#reproduce-the-checks) · [Verifier revision](https://github.com/PalomarRegistry/PalomarSubmission/tree/14aa8d6b3c2f14a8540605e37144560b9a00e7e7)

## Standalone reference sizes

The pinned Palomar verifier sets a limit of 1,000 lines and 100 KiB per challenge file. The local protected replays accepted the following larger references with the size limit relaxed. Their recorded hashes identify the solution exports accepted by all three kernels. [Verifier revision](https://github.com/PalomarRegistry/PalomarSubmission/blob/14aa8d6b3c2f14a8540605e37144560b9a00e7e7/scripts/verify_submission.py)

| Configuration | Reference lines | Reference bytes |
| --- | ---: | ---: |
| [choice-at-omega-one-every-finite-size](choice-at-omega-one-every-finite-size/comparator.json) | 1,199 | 59,855 |
| [edm-countable-unions-permutation-model](edm-countable-unions-permutation-model/comparator.json) | 2,205 | 103,171 |
| [finite-automata-generation-complexity](finite-automata-generation-complexity/comparator.json) | 1,278 | 54,645 |
| [frucht-and-weak-antifoundation-implication](frucht-and-weak-antifoundation-implication/comparator.json) | 1,700 | 78,047 |
| [joint-distance-forest-counts-classification](joint-distance-forest-counts-classification/comparator.json) | 2,064 | 93,925 |
| [lehmer-rotation-patterns](lehmer-rotation-patterns/comparator.json) | 2,421 | 99,113 |
| [mso-caterpillar-forests](mso-caterpillar-forests/comparator.json) | 1,802 | 82,274 |
| [orientation-deck](orientation-deck/comparator.json) | 1,629 | 67,841 |
| [parking-excedances](parking-excedances/comparator.json) | 1,107 | 147,820 |
| [private-list-learning-on-products](private-list-learning-on-products/comparator.json) | 1,476 | 70,548 |
| [projective-amorphous-powers-equivalence](projective-amorphous-powers-equivalence/comparator.json) | 3,201 | 155,902 |
| [random-graph-independence-roots](random-graph-independence-roots/comparator.json) | 1,203 | 65,373 |
| [shortest-path-homomorphisms](shortest-path-homomorphisms/comparator.json) | 2,198 | 100,913 |
| [three-gaps-in-graph-limit-laws](three-gaps-in-graph-limit-laws/comparator.json) | 1,287 | 55,858 |
| [type-d-interlacing](type-d-interlacing/comparator.json) | 1,914 | 99,594 |

## Jack Lax trace obstruction in degree three

The ordinary repository comparator and an independently compiled reference both passed. Lean and NanoDa accepted the exported declarations. Con-ron verified 2,194 declarations. The receipt records the axiom dependencies of each of the seven targets. [Configuration](mickler-trace-counterexamples/comparator.json) · [Verification record](mickler-trace-counterexamples/verification.json)

## Coulter–Do tableau sums through rank three

All four targets passed the repository comparator and the isolated three-kernel check. Con-ron verified 1,867 declarations. The rank-three matching count uses no axioms. [Configuration](coulter-do-tableau-sums-finite/comparator.json) · [Verification record](coulter-do-tableau-sums-finite/verification.json)

## The finite-hypergraph diagonal and class-size argument

All three targets passed the ordinary comparator and independent kernel replay. Con-ron verified 554 declarations. The equivalence-relation theorem is axiom-free. [Configuration](uncountable-hypergraph-diagonal/comparator.json) · [Verification record](uncountable-hypergraph-diagonal/verification.json)

## The six-arm Oja kernel on a geodesic graph

The ten target theorems compute the ordered-triple expectation and prove the diffuse offset estimates used in the counterexample. The isolated Lean, NanoDa and Con-Ron runs accepted the exported proof, with Con-Ron verifying 11,912 declarations. [Configuration](oja-six-arm-kernel/comparator.json) · [Verification record](oja-six-arm-kernel/verification.json)

## Sparse ReLU networks on finite algebraic and rational samples

Four declarations identify the compiled real ordered-ring sentence with failure of topological closedness for an arbitrary sparse architecture on a finite sample. The ordinary comparator and the isolated Lean, NanoDa and Con-Ron checks accepted the solution. The independent replay checked 11,070 declarations. [Configuration](relu-closedness-decision-samples/comparator.json) · [Verification record](relu-closedness-decision-samples/verification.json)

## Optimal weights on the three corners

The comparator checks the exact three-corner energy deficit and its sharp equality case for arbitrary normalized weights. [Configuration](reuleaux-three-corner-deficit/comparator.json) · [Verification record](reuleaux-three-corner-deficit/verification.json)

## The clipped metric construction

The protected comparison checks the clipped triangle inequality, the explicit two-sided radial estimates, and existence of the corresponding MetricSpace structure. [Configuration](disconnected-riesz-metric/comparator.json) · [Verification record](disconnected-riesz-metric/verification.json)

## Incompressible paths through binary block lists

Three declarations give simultaneous conditional description-length lower bounds along a single infinite path. The independent Con-Ron replay verified 7,565 declarations. [Configuration](prescribed-bernoulli-dimension-witness-blocks/comparator.json) · [Verification record](prescribed-bernoulli-dimension-witness-blocks/verification.json)

## An analytic equivalence relation with continuum-sized classes and no generating Borel hypergraph

The full existential statement quantifies over every Borel finite-arity edge family. The proof constructs the analytic relation, proves a Cantor-space bijection for every class, and excludes a generating family by measurable simultaneous fusion and universal well-founded Borel coding. [Configuration](uncountable-classes-no-borel-hypergraph/comparator.json) · [Verification record](uncountable-classes-no-borel-hypergraph/verification.json)

## All normalized Jack–Lax eigenfunction equations through weight five

Three Lean comparator targets check label exhaustiveness, the 45 normalized polynomial identities over arbitrary commutative rings, and the exact number of labels. The independent Con-Ron replay verified 4,388 declarations. [Configuration](jack-lax-integrality-through-five/comparator.json) · [Verification record](jack-lax-integrality-through-five/verification.json)

## Submodularity for positive-semidefinite wedge branches

The four comparator targets establish the full positive-semidefinite implication in the matrix formulation, using normalized probability weights and a proved variational characterization. [Configuration](wedge-submodularity-positive-semidefinite/comparator.json) · [Verification record](wedge-submodularity-positive-semidefinite/verification.json)

## The marked Cherednik operator and integral power-sum identities

Five theorems establish the all-degree operator intertwining, augmented-monomial integrality and the Laurent intersection. The independent replay accepted 8,494 declarations. [Configuration](jack-lax-integrality-ingredients/comparator.json) · [Verification record](jack-lax-integrality-ingredients/verification.json)

## A simultaneous binary joint-type path with a conditional complexity bound

Four declarations check exact conditional type counts, finite common codebooks and the resulting infinite word. Con-Ron verified the 9,126-declaration export. [Configuration](prescribed-bernoulli-dimension-witness-type-path/comparator.json) · [Verification record](prescribed-bernoulli-dimension-witness-type-path/verification.json)

## Zero-tail specialization of the Cherednik operator

Six target declarations check zero deletion in the full polynomial operator and its action on marked power-sum inputs over every field. The independent Con-Ron replay accepted 8,136 declarations. [Configuration](jack-lax-zero-tail-specialization/comparator.json) · [Verification record](jack-lax-zero-tail-specialization/verification.json)

## Strict supermultiplicativity of maximum diversity

The three checked declarations construct the 45-point metric, prove its maximum diversity is 128/9, and bound the growth of its even powers by the factor (135/128)^k. The sealed comparison passed both Lean kernels, and Con-Ron replayed 16,287 declarations. [Configuration](metric-products-maximum-diversity/comparator.json) · [Verification record](metric-products-maximum-diversity/verification.json)

## The cyclic tower reduction for all exponents

The two targets establish the root–conjugacy equivalence and the exact number and masses of the invariant atoms on the explicit finite product. [Configuration](power-loci-finite-reduction/comparator.json) · [Verification record](power-loci-finite-reduction/verification.json)

## Integral witnesses for every one-row and one-column Jack–Lax shape

Ten declarations verify both normalized marked eigenfunctions in every positive weight, the common empty case, their symmetric cut-and-join equation and pure V₁ normalization. The witnesses are polynomials over ℤ[ε₁,ε₂]. [Configuration](jack-lax-integral-rows-and-columns/comparator.json) · [Verification record](jack-lax-integral-rows-and-columns/verification.json)

## Uniqueness from the fixed eigenvalue and symmetric Jack constant

Four declarations prove the strict ordering of row-end contents and the injectivity of the symmetric constant-term map on each fixed eigenspace, including repeated eigenvalues across different diagrams. The spectral basis and its independent Jack constants are stated as hypotheses. [Configuration](jack-lax-normalization-uniqueness/comparator.json) · [Verification record](jack-lax-normalization-uniqueness/verification.json)

## Oscillation of the Cantor magnitude series

The checker compares convergence of the defining series, its exact functional equation, the bounds at both scales, and nonexistence of a finite ratio limit. [Configuration](cantor-magnitude-oscillation/comparator.json) · [Verification record](cantor-magnitude-oscillation/verification.json)
