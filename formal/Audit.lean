import Return

-- The handoff, its four arithmetic witnesses and the timing control.
#check Return.Handoff.oneBitHandoff
#print axioms Return.Handoff.oneBitHandoff
#check Return.Handoff.oneBitHandoff.fourSquareReturns
#print axioms Return.Handoff.oneBitHandoff.fourSquareReturns
#check Return.Handoff.ordinalNeedsNoHistory
#print axioms Return.Handoff.ordinalNeedsNoHistory
#check Return.Handoff.fixedLengthPositive
#print axioms Return.Handoff.fixedLengthPositive
#check Return.Handoff.initialForms
#print axioms Return.Handoff.initialForms

-- The common observation at F₄.
#check Return.Clocked.clockedHandoff
#print axioms Return.Clocked.clockedHandoff
#check Return.Clocked.firstSquarePair
#print axioms Return.Clocked.firstSquarePair
#check Return.Clocked.sameObservation
#print axioms Return.Clocked.sameObservation
#check Return.Clocked.earlierDeparture
#print axioms Return.Clocked.earlierDeparture

-- Policy stops, elapsed steps and the published calibration.
#check Return.records259
#print axioms Return.records259
#check Return.delay259
#print axioms Return.delay259
#check Return.records671
#print axioms Return.records671
#check Return.delay671
#print axioms Return.delay671
#check Return.calibration
#print axioms Return.calibration

-- Bounded common-prefix census.
#check Return.literalCensus
#print axioms Return.literalCensus
#check Return.normalizedFirstMiss
#print axioms Return.normalizedFirstMiss
#check Return.normalized115
#print axioms Return.normalized115

-- The upper-half bit at an exact queue entry and at a live prime-key query.
#check Return.PrimeKey.committedPrimeBit
#print axioms Return.PrimeKey.committedPrimeBit
#check Return.PrimeKey.primeKeyCompression
#print axioms Return.PrimeKey.primeKeyCompression
#check Return.PrimeKey.squareModRadicand
#print axioms Return.PrimeKey.squareModRadicand
#check Return.PrimeKey.rootsEqualOrOpposite
#print axioms Return.PrimeKey.rootsEqualOrOpposite
#check Return.PrimeKey.primeSnapshotLookup
#print axioms Return.PrimeKey.primeSnapshotLookup
#check Return.PrimeKey.keyThreeBit
#print axioms Return.PrimeKey.keyThreeBit

-- The key-15 collision and the two observers' actual stops.
#check Return.PrimeKey.departure25853
#print axioms Return.PrimeKey.departure25853
#check Return.PrimeKey.compositeFalseMatch
#print axioms Return.PrimeKey.compositeFalseMatch
#check Return.PrimeKey.signsAt15
#print axioms Return.PrimeKey.signsAt15
#check Return.PrimeKey.afterFalseMatch
#print axioms Return.PrimeKey.afterFalseMatch

-- One F₁ message before either root-15 query.
#check Return.TwoBit.twoBitHandoff
#print axioms Return.TwoBit.twoBitHandoff
#check Return.TwoBit.fixedLengthAtLeastTwo
#print axioms Return.TwoBit.fixedLengthAtLeastTwo
#check Return.TwoBit.sixReturns
#print axioms Return.TwoBit.sixReturns
#check Return.TwoBit.openingCoefficients
#print axioms Return.TwoBit.openingCoefficients
#check Return.TwoBit.attainableMessages
#print axioms Return.TwoBit.attainableMessages

-- Classify outward occurrences first, then price the handoff on odd composites.
#check Return.TwoBit.inputsWithBoth
#print axioms Return.TwoBit.inputsWithBoth
#check Return.TwoBit.candidateList
#print axioms Return.TwoBit.candidateList
#check Return.TwoBit.fourDivisorRows
#print axioms Return.TwoBit.fourDivisorRows
#check Return.TwoBit.lowBitsCollision
#print axioms Return.TwoBit.lowBitsCollision
#check Return.TwoBit.primeRows
#print axioms Return.TwoBit.primeRows
#check Return.TwoBit.compositeInputs
#print axioms Return.TwoBit.compositeInputs
#check Return.TwoBit.compositeOneBitHandoff
#print axioms Return.TwoBit.compositeOneBitHandoff

-- The private mark changes the identification obligation at four shared queries.
#check Return.Marked.ordinaryTrace
#print axioms Return.Marked.ordinaryTrace
#check Return.Marked.liveAt59
#print axioms Return.Marked.liveAt59
#check Return.Marked.fourTests
#print axioms Return.Marked.fourTests
#check Return.Marked.identifyMarked
#print axioms Return.Marked.identifyMarked
#check Return.Marked.turnNeedsNoBits
#print axioms Return.Marked.turnNeedsNoBits
#check Return.Marked.fourMessages
#print axioms Return.Marked.fourMessages

-- From the signed recurrence to one sign per distinct prime of the queue key.
#check Return.forwardInvariant
#print axioms Return.forwardInvariant
#check Return.LocalSigns.eligibleRootOddCoprime
#print axioms Return.LocalSigns.eligibleRootOddCoprime
#check Return.LocalSigns.primePowerRoots
#print axioms Return.LocalSigns.primePowerRoots
#check Return.LocalSigns.primePowerSign
#print axioms Return.LocalSigns.primePowerSign
#check Return.LocalSigns.memPrimeDivisors
#print axioms Return.LocalSigns.memPrimeDivisors
#check Return.LocalSigns.signCount
#print axioms Return.LocalSigns.signCount
#check Return.LocalSigns.signsEqIff
#print axioms Return.LocalSigns.signsEqIff

-- Position, surviving suffix, and independent runs up to the ordinary stop.
#check Return.LocalSigns.firstMatchAndConsume
#print axioms Return.LocalSigns.firstMatchAndConsume
#check Return.LocalSigns.independentWalk
#print axioms Return.LocalSigns.independentWalk
#check Return.LocalSigns.compressedSquares
#print axioms Return.LocalSigns.compressedSquares
#check Return.LocalSigns.fourSignsAt15
#print axioms Return.LocalSigns.fourSignsAt15
#check Return.LocalSigns.wrongFirst7433
#print axioms Return.LocalSigns.wrongFirst7433

-- Save the forward position and continue after a completed unit return.
#check Return.Resume.checkpointRace
#print axioms Return.Resume.checkpointRace
#check Return.Resume.imperfectMemoryCost
#print axioms Return.Resume.imperfectMemoryCost
#check Return.Resume.checkpointPrices
#print axioms Return.Resume.checkpointPrices

-- A congruent square whose gap quotient divides twice the integer square root.
#check Return.immediateReturn
#print axioms Return.immediateReturn
#check Return.inverseRootAtS
#print axioms Return.inverseRootAtS
#check Return.reverseSquareFirstCheck
#print axioms Return.reverseSquareFirstCheck

-- All parameters, with reachability and records on the ordinary exact walk.
#check Return.PrefixFamily.oneBitHandoff
#print axioms Return.PrefixFamily.oneBitHandoff
#check Return.PrefixFamily.fixedLengthPositive
#print axioms Return.PrefixFamily.fixedLengthPositive
#check Return.PrefixFamily.oddComposites
#print axioms Return.PrefixFamily.oddComposites
#check Return.PrefixFamily.sevenDivides
#print axioms Return.PrefixFamily.sevenDivides
#check Return.PrefixFamily.radicand_eq
#print axioms Return.PrefixFamily.radicand_eq
#check Return.PrefixFamily.inputSqrt
#print axioms Return.PrefixFamily.inputSqrt
#check Return.PrefixFamily.opening
#print axioms Return.PrefixFamily.opening
#check Return.PrefixFamily.firstFour
#print axioms Return.PrefixFamily.firstFour
#check Return.PrefixFamily.secondCoefficients
#print axioms Return.PrefixFamily.secondCoefficients
#check Return.PrefixFamily.firstEligible
#print axioms Return.PrefixFamily.firstEligible
#check Return.PrefixFamily.firstExactSquare
#print axioms Return.PrefixFamily.firstExactSquare
#check Return.PrefixFamily.squareReturn
#print axioms Return.PrefixFamily.squareReturn
#check Return.PrefixFamily.firstOutcome
#print axioms Return.PrefixFamily.firstOutcome
#check Return.PrefixFamily.publicInputGcd
#print axioms Return.PrefixFamily.publicInputGcd
#check Return.PrefixFamily.publicInputControl
#print axioms Return.PrefixFamily.publicInputControl
#check Return.PrefixFamily.ordinaryQueueKeys
#print axioms Return.PrefixFamily.ordinaryQueueKeys

-- A common, arbitrarily prescribed binary prefix is public too.
#check Return.PrefixGame.prefixHandoff
#print axioms Return.PrefixGame.prefixHandoff
#check Return.PrefixGame.fillsCylinder
#print axioms Return.PrefixGame.fillsCylinder
#check Return.PrefixGame.contains_iff_digits
#print axioms Return.PrefixGame.contains_iff_digits
#check Return.PrefixGame.nextMove
#print axioms Return.PrefixGame.nextMove

-- One serial walker, with opaque checkpoints and a paid first reverse check.
#check Return.Serial.factorRoute
#print axioms Return.Serial.factorRoute
#check Return.Serial.factorCost
#print axioms Return.Serial.factorCost
#check Return.Serial.commonFirstTick
#print axioms Return.Serial.commonFirstTick

-- The price of a deadline when the immediate turn always works.
#check Return.Deadline.priceOfDeadline
#print axioms Return.Deadline.priceOfDeadline
#check Return.Deadline.deadlineSeparation
#print axioms Return.Deadline.deadlineSeparation
#check Return.Deadline.forcedEleven
#print axioms Return.Deadline.forcedEleven
#check Return.Deadline.elevenTickSquares
#print axioms Return.Deadline.elevenTickSquares
#check Return.Deadline.commonHandoff
#print axioms Return.Deadline.commonHandoff
#check Return.Deadline.turningWorks
#print axioms Return.Deadline.turningWorks
#check Return.Deadline.privateRegisters
#print axioms Return.Deadline.privateRegisters
#check Return.Deadline.initializerRevealsBit
#print axioms Return.Deadline.initializerRevealsBit
#check Return.Deadline.immediateReceipts
#print axioms Return.Deadline.immediateReceipts
#check Return.Deadline.passReceipts
#print axioms Return.Deadline.passReceipts
#check Return.Deadline.registeredReceipts
#print axioms Return.Deadline.registeredReceipts

-- Two zero-bit policies at F₁₄: probe F₁₆, or use the public opening square root.
#check Return.Deadline.Control.controlDeadline
#print axioms Return.Deadline.Control.controlDeadline
#check Return.Deadline.Control.controlHandoff
#print axioms Return.Deadline.Control.controlHandoff
#check Return.Deadline.Control.controlSquares
#print axioms Return.Deadline.Control.controlSquares
#check Return.Deadline.Control.squareAtSixteen
#print axioms Return.Deadline.Control.squareAtSixteen
#check Return.Deadline.Control.probeReceipts
#print axioms Return.Deadline.Control.probeReceipts
#check Return.Deadline.Control.probePrices
#print axioms Return.Deadline.Control.probePrices
#check Return.Deadline.Control.openingRoots
#print axioms Return.Deadline.Control.openingRoots
#check Return.Deadline.Control.openingRootReceipts
#print axioms Return.Deadline.Control.openingRootReceipts

-- Recover the odd input by one paid advance and remove arbitrary departure advice.
#check Return.Serial.consecutiveObservations
#print axioms Return.Serial.consecutiveObservations
#check Return.Serial.selectRoute_spec
#print axioms Return.Serial.selectRoute_spec
#check Return.Serial.oneExtraTickFrom
#print axioms Return.Serial.oneExtraTickFrom
#check Return.Serial.oneExtraTick
#print axioms Return.Serial.oneExtraTick
#check Return.Serial.adviceCeiling
#print axioms Return.Serial.adviceCeiling

-- The three-row deadline certificate, checked on the actual arithmetic.
#check Return.DeadlineFamily.Raw.outwardCertificate
#print axioms Return.DeadlineFamily.Raw.outwardCertificate
#check Return.DeadlineFamily.Raw.returnCertificate
#print axioms Return.DeadlineFamily.Raw.returnCertificate
#check Return.DeadlineFamily.forwardStep
#print axioms Return.DeadlineFamily.forwardStep
#check Return.DeadlineFamily.eligible
#print axioms Return.DeadlineFamily.eligible
#check Return.DeadlineFamily.inverseStart
#print axioms Return.DeadlineFamily.inverseStart
#check Return.DeadlineFamily.initializerRevealsBit
#print axioms Return.DeadlineFamily.initializerRevealsBit
#check Return.DeadlineFamily.threeReturns
#print axioms Return.DeadlineFamily.threeReturns
#check Return.DeadlineFamily.ordinaryHandoff
#print axioms Return.DeadlineFamily.ordinaryHandoff
#check Return.DeadlineFamily.commonCutoff
#print axioms Return.DeadlineFamily.commonCutoff
#check Return.DeadlineFamily.publicAt
#print axioms Return.DeadlineFamily.publicAt
#check Return.DeadlineFamily.threeRows
#print axioms Return.DeadlineFamily.threeRows
#check Return.DeadlineFamily.forcedEleven
#print axioms Return.DeadlineFamily.forcedEleven
#check Return.DeadlineFamily.registeredWins
#print axioms Return.DeadlineFamily.registeredWins
#check Return.DeadlineFamily.separation
#print axioms Return.DeadlineFamily.separation

-- The 11/12 optimum inside every prescribed cylinder, with the prefix public.
#check Return.DeadlineFamily.prefixDeadline
#print axioms Return.DeadlineFamily.prefixDeadline
#check Return.DeadlineFamily.progression
#print axioms Return.DeadlineFamily.progression
#check Return.DeadlineFamily.growthAndSpacing
#print axioms Return.DeadlineFamily.growthAndSpacing
#check Return.DeadlineFamily.gapAtInputSize
#print axioms Return.DeadlineFamily.gapAtInputSize

-- The price of finding a route, its source, and the first symmetry.
#check Return.RouteSearch.probeResidue
#print axioms Return.RouteSearch.probeResidue
#check Return.RouteSearch.routeAfterProbe
#print axioms Return.RouteSearch.routeAfterProbe
#check Return.RouteSearch.inputResidue
#print axioms Return.RouteSearch.inputResidue
#check Return.RouteSearch.sharedExample10
#print axioms Return.RouteSearch.sharedExample10
#check Return.RouteSearch.offFamily
#print axioms Return.RouteSearch.offFamily
#check Return.RouteSearch.sameSymmetry473
#print axioms Return.RouteSearch.sameSymmetry473
#check Return.RouteCertificate.firstHit
#print axioms Return.RouteCertificate.firstHit
#check Return.RouteCertificate.words473
#print axioms Return.RouteCertificate.words473
#check Return.RouteCertificate.rejectedWord77
#print axioms Return.RouteCertificate.rejectedWord77
#check Return.RouteSearch.pastUnit77
#print axioms Return.RouteSearch.pastUnit77
#check Return.RouteSearch.queue13207
#print axioms Return.RouteSearch.queue13207
#check Return.RouteSearch.rows13207
#print axioms Return.RouteSearch.rows13207
#check Return.RouteSearch.route13207
#print axioms Return.RouteSearch.route13207
#check Return.RouteSearch.forced13207
#print axioms Return.RouteSearch.forced13207
#check Return.DeadlineFamily.fillsPrefix
#print axioms Return.DeadlineFamily.fillsPrefix
#check Return.DeadlineFamily.leadingTen
#print axioms Return.DeadlineFamily.leadingTen
#check Return.DeadlineFamily.example10
#print axioms Return.DeadlineFamily.example10
#check Return.DeadlineFamily.example10Separation
#print axioms Return.DeadlineFamily.example10Separation
#check Return.DeadlineFamily.example101
#print axioms Return.DeadlineFamily.example101
#check Return.DeadlineFamily.squareRootGrid
#print axioms Return.DeadlineFamily.squareRootGrid

-- Source selection from a word of the fresh paid observation.
#check Return.WordProbe.prefixHandoff_sound
#print axioms Return.WordProbe.prefixHandoff_sound
#check Return.WordProbe.timely_iff
#print axioms Return.WordProbe.timely_iff
#check Return.WordProbe.executes
#print axioms Return.WordProbe.executes
#check Return.WordProbe.includesWin
#print axioms Return.WordProbe.includesWin
#check Return.WordProbe.oneRead_iff
#print axioms Return.WordProbe.oneRead_iff
#check Return.WordProbe.lowWord_identifies
#print axioms Return.WordProbe.lowWord_identifies
#check Return.WordProbe.sample_sound
#print axioms Return.WordProbe.sample_sound
#check Return.WordProbe.Sixteen.tailIdentity
#print axioms Return.WordProbe.Sixteen.tailIdentity
#check Return.WordProbe.Sixteen.observations
#print axioms Return.WordProbe.Sixteen.observations
#check Return.WordProbe.Sixteen.collisions
#print axioms Return.WordProbe.Sixteen.collisions
#check Return.WordProbe.Sixteen.noSingleAddress
#print axioms Return.WordProbe.Sixteen.noSingleAddress
#check Return.WordProbe.Sixteen.twoReads
#print axioms Return.WordProbe.Sixteen.twoReads
#check Return.WordProbe.Sixteen.noConstant
#print axioms Return.WordProbe.Sixteen.noConstant
#check Return.WordProbe.Sixteen.fourLowWords
#print axioms Return.WordProbe.Sixteen.fourLowWords
#check Return.WordProbe.Sixteen.machineAddresses
#print axioms Return.WordProbe.Sixteen.machineAddresses
#check Return.WordProbe.Sixteen.addressFour
#print axioms Return.WordProbe.Sixteen.addressFour
#check Return.WordProbe.smallObservations
#print axioms Return.WordProbe.smallObservations
#check Return.WordProbe.fixedAddressFails
#print axioms Return.WordProbe.fixedAddressFails
#check Return.WordProbe.publicAddressWins
#print axioms Return.WordProbe.publicAddressWins

-- Public completions, shared sources and three ways to play from the same F6.
#check PublicWordPolicy.retainsInput
#print axioms PublicWordPolicy.retainsInput
#check PublicWordPolicy.completeTables
#print axioms PublicWordPolicy.completeTables
#check PublicWordPolicy.atCommonDeadline
#print axioms PublicWordPolicy.atCommonDeadline
#check PublicWordPolicy.timesAndDivisors
#print axioms PublicWordPolicy.timesAndDivisors
#check PublicWordPolicy.beforeCommonSource
#print axioms PublicWordPolicy.beforeCommonSource
#check PublicPolicyCloseout.fixedAndPaidReceipts
#print axioms PublicPolicyCloseout.fixedAndPaidReceipts
#check PublicPolicyCloseout.actions
#print axioms PublicPolicyCloseout.actions
#check PublicPolicyCloseout.ordinaryReceipts
#print axioms PublicPolicyCloseout.ordinaryReceipts
#check PublicPolicyCloseout.noEarlier
#print axioms PublicPolicyCloseout.noEarlier

-- The first winning machine word at address 27 and the three fixed addresses across promises.
#check WordAddressReview.observations
#print axioms WordAddressReview.observations
#check WordAddressReview.firstReturns
#print axioms WordAddressReview.firstReturns
#check WordAddressReview.collisions
#print axioms WordAddressReview.collisions
#check WordAddressCloseout.firstDifferentBit
#print axioms WordAddressCloseout.firstDifferentBit
#check WordAddressReview.firstSeparatingWord
#print axioms WordAddressReview.firstSeparatingWord
#check WordAddressReview.addresses
#print axioms WordAddressReview.addresses
#check WordAddressCloseout.noFixedPair
#print axioms WordAddressCloseout.noFixedPair
#check WordAddressCloseout.fixedTriple
#print axioms WordAddressCloseout.fixedTriple

-- A committed source at word two and an eleven-tick live controller using bit two of word zero.
#check PublicWordPolicy.Three.observations
#print axioms PublicWordPolicy.Three.observations
#check PublicWordPolicy.Three.addressTests
#print axioms PublicWordPolicy.Three.addressTests
#check PublicPolicyCloseout.lowAddressReceipts
#print axioms PublicPolicyCloseout.lowAddressReceipts
